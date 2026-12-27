/-
H.8(a). The zero sums are exactly the invariance of labelled directional
derivatives under spatially constant, time-dependent shifts. Each slot
can use a different background and shift. Repeated physical labels are
allowed. Proofs do not sum the other slots away.
-/
import FH.C86Z_Guard

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α X T : Type} [Fintype α] [Fintype X] [Fintype T] {A : Jet α}

/-- Add w t at every site of time t. The definition sums over preimages,
so no injectivity assumption is needed. -/
def translate (v : T → X → α) (p : α → ℂ) (w : T → ℂ) (a : α) : ℂ :=
  p a + ∑ t, ∑ x, if v t x = a then w t else 0

theorem translate_pair (v : T → X → α) (p f : α → ℂ) (w : T → ℂ) :
    ∑ a, translate v p w a * f a =
      (∑ a, p a * f a) + ∑ t, w t * ∑ x, f (v t x) := by
  simp only [translate, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  simp [ite_mul]

/-- Contract only slot i against a source direction. -/
def probe (p : α → ℂ) (i : Fin 4) (A : Jet α) : Jet α := fun u =>
  if u i = none then ∑ a, p a * A (update u i (some a)) else 0

theorem probe_translate (v : T → X → α) (p : α → ℂ) (w : T → ℂ)
    (i : Fin 4) (A : Jet α) :
    probe (translate v p w) i A = probe p i A + ∑ t, Jet.base (w t) * hit (v t) i A := by
  ext u
  by_cases hi : u i = none
  · simp only [probe, hi, if_true, Jet.add_cf, Jet.sum_cf, Jet.base_mul, hit_apply]
    exact translate_pair v p (fun a => A (update u i (some a))) w
  · simp [probe, hi]

/-- Equivalence at every background direction. For the reverse implication
even invariance at one fixed background and all time unit vectors suffices. -/
theorem shift_iff (v : T → X → α) (p : α → ℂ) :
    (∀ w i, probe (translate v p w) i A = probe p i A) ↔
    ∀ t, ZeroSum (v t) A := by
  constructor
  · intro h t
    rw [zeroSum_iff]
    intro i
    have e := h (fun k => if k = t then 1 else 0) i
    rw [probe_translate, add_eq_left] at e
    have hb : (Jet.base 0 : Jet α) = 0 := map_zero Jet.scalar
    have ho : (Jet.base 1 : Jet α) = 1 := rfl
    simpa [apply_ite Jet.base, hb, ho, ite_mul] using e
  · intro h w i
    rw [probe_translate]
    simp only [fun t => zeroSum_iff.mp (h t) i, mul_zero, Finset.sum_const_zero, add_zero]

theorem hit_probe (v : X → α) (p : α → ℂ) (i j : Fin 4) (A : Jet α) :
    hit v i (probe p j A) = probe p j (hit v i A) := by
  ext u
  by_cases h : i = j
  · subst j; simp [probe]
  by_cases hi : u i = none
  · by_cases hj : u j = none
    · simp only [hit_apply, probe, update_of_ne h, update_of_ne (Ne.symm h),
        hi, hj, if_true, update_comm h, Finset.mul_sum]
      exact Finset.sum_comm
    · simp [probe, Ne.symm h, hi, hj]
  · simp [probe, h, hi]

theorem ZeroSum.probe_one {v : X → α} (h : ZeroSum v A) (p : α → ℂ) (i : Fin 4) :
    ZeroSum v (probe p i A) := by
  rw [zeroSum_iff] at h ⊢
  intro j
  rw [hit_probe, h j]
  ext u
  simp [probe]

/-- Contract an arbitrary list of slot positions, retaining a jet in all
remaining slots. In particular one may use the list of any fixed subset. -/
def probes (p : Fin 4 → α → ℂ) (A : Jet α) : List (Fin 4) → Jet α
  | [] => A
  | i :: s => probe (p i) i (probes p A s)

theorem ZeroSum.probe_many {v : X → α} (h : ZeroSum v A)
    (p : Fin 4 → α → ℂ) (s : List (Fin 4)) : ZeroSum v (probes p A s) := by
  induction s with
  | nil => exact h
  | cons i s ih => exact ih.probe_one _ _

theorem probes_translate {v : T → X → α} (h : ∀ t, ZeroSum (v t) A)
    (p : Fin 4 → α → ℂ) (w : Fin 4 → T → ℂ) (s : List (Fin 4)) :
    probes (fun i => translate v (p i) (w i)) A s = probes p A s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [probes, probes, ih]
    exact (shift_iff v (p i)).mpr (fun t => (h t).probe_many p s) _ _

omit [Fintype α] in
/-- The usual centering step, with every other label fixed. -/
theorem ZeroSum.center {v : X → α} (h : ZeroSum v A)
    (p : X → ℂ) (c : ℂ) (u : Slot α) (i : Fin 4) :
    ∑ x, (p x - c) * A (update u i (some (v x))) =
      ∑ x, p x * A (update u i (some (v x))) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h.leg, mul_zero, sub_zero]

#print axioms translate_pair
#print axioms probe_translate
#print axioms shift_iff
#print axioms hit_probe
#print axioms ZeroSum.probe_one
#print axioms ZeroSum.probe_many
#print axioms probes_translate
#print axioms ZeroSum.center
end FH.C86Z
