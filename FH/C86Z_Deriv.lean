/-
H.8(a). Restriction away from a specified slot, and the derivative in a
spatially constant density direction on that slot. The derivative takes
values in jets with the specified slot vacant. Hence the product rule
uses the restrictions of the two factors.
-/
import FH.C86Z_Cov

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α X : Type} [Fintype α]

/-- Zero on all words carrying a label in slot i. -/
def Clear (i : Fin 4) (A : Jet α) : Prop := ∀ u : Slot α, u i ≠ none → A u = 0

theorem Clear.mul {i : Fin 4} {A B : Jet α} (ha : Clear i A) (hb : Clear i B) :
    Clear i (A * B) := by
  intro u hi
  rw [mul_splits]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h : i ∈ S
  · rw [ha _ (by simpa [keep, h] using hi), zero_mul]
  · rw [hb _ (by simpa [rest, h] using hi), mul_zero]

/-- Restrict a jet to have no dependence on slot i. -/
def blank (i : Fin 4) : Jet α →+* Jet α where
  toFun A := fun u => if u i = none then A u else 0
  map_zero' := by ext u; simp
  map_one' := by
    ext u
    by_cases h : u = vacant
    · subst u; simp [vacant]
    · simp [h]
  map_add' A B := by ext u; simp [ite_add_ite]
  map_mul' A B := by
    ext u
    by_cases hi : u i = none
    · simp only [mul_splits, hi, if_true]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [keep, rest, hi]
    · have hh (F : Jet α) : Clear i (fun b => if b i = none then F b else 0 : Jet α) := by
        intro b hb
        simp [hb]
      exact (if_neg hi).trans ((hh A).mul (hh B) u hi).symm

@[simp] theorem blank_apply (i : Fin 4) (A : Jet α) (u : Slot α) :
    blank i A u = if u i = none then A u else 0 := rfl

theorem clear_blank (i : Fin 4) (A : Jet α) : Clear i (blank i A) := by
  intro u h
  simp [h]

@[simp] theorem blank_base (i : Fin 4) (z : ℂ) :
    blank i (Jet.base z : Jet α) = Jet.base z := by
  ext u
  by_cases h : u = vacant
  · subst u; simp [vacant]
  · simp [h]

variable [Fintype X]

/-- Coefficient of a constant density perturbation in slot i with every
other slot left free. -/
def hit (v : X → α) (i : Fin 4) : Jet α →+ Jet α where
  toFun A := fun u => if u i = none then ∑ x, A (update u i (some (v x))) else 0
  map_zero' := by ext u; simp
  map_add' A B := by ext u; simp [Finset.sum_add_distrib, ite_add_ite]

@[simp] theorem hit_apply (v : X → α) (i : Fin 4) (A : Jet α) (u : Slot α) :
    hit v i A u = if u i = none then ∑ x, A (update u i (some (v x))) else 0 := rfl

theorem clear_hit (v : X → α) (i : Fin 4) (A : Jet α) : Clear i (hit v i A) := by
  intro u h
  simp [h]

@[simp] theorem hit_base (v : X → α) (i : Fin 4) (z : ℂ) :
    hit v i (Jet.base z) = 0 := by
  ext u
  rw [hit_apply, (ZeroSum.base v z).leg]
  simp

@[simp] theorem hit_one (v : X → α) (i : Fin 4) : hit v i 1 = 0 := hit_base v i 1

theorem hit_mul (v : X → α) (i : Fin 4) (A B : Jet α) :
    hit v i (A * B) = blank i A * hit v i B + hit v i A * blank i B := by
  ext u
  by_cases hi : u i = none
  · rw [hit_apply, if_pos hi, Jet.add_cf]
    simp only [mul_leg A B u i hi]
    rw [Finset.sum_comm, mul_splits, mul_splits, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hk : keep u S i = none := by simp [keep, hi]
    have hr : rest u S i = none := by simp [rest, hi]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [blank_apply, hit_apply, hk, hr, if_true]
  · rw [hit_apply, if_neg hi, Jet.add_cf,
      ((clear_blank i A).mul (clear_hit v i B)) u hi,
      ((clear_hit v i A).mul (clear_blank i B)) u hi, add_zero]

theorem hit_pow (v : X → α) (i : Fin 4) (A : Jet α) (n : ℕ) :
    hit v i (A ^ (n + 1)) = (n + 1 : Jet α) * blank i A ^ n * hit v i A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n + 1), hit_mul, ih, map_pow, Nat.cast_succ]
    ring

theorem cov_iff {v : X → α} {q : ℂ} {A : Jet α} :
    Cov v q A ↔ ∀ i, hit v i A = Jet.base q * blank i A := by
  constructor
  · intro h i
    ext u
    by_cases hi : u i = none
    · simp [hi, h u i hi]
    · simp [hi]
  · intro h u i hi
    have e := congrArg (fun a : Jet α => a u) (h i)
    simpa [hi] using e

theorem zeroSum_iff {v : X → α} {A : Jet α} :
    ZeroSum v A ↔ ∀ i, hit v i A = 0 := by
  have h : (Jet.base 0 : Jet α) = 0 := map_zero Jet.scalar
  rw [ZeroSum, cov_iff]
  simp only [h, zero_mul]

#print axioms Clear.mul
#print axioms blank
#print axioms blank_apply
#print axioms clear_blank
#print axioms blank_base
#print axioms hit
#print axioms hit_apply
#print axioms clear_hit
#print axioms hit_base
#print axioms hit_one
#print axioms hit_mul
#print axioms hit_pow
#print axioms cov_iff
#print axioms zeroSum_iff
end FH.C86Z
