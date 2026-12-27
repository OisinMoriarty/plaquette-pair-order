/-
  A physical crossing in a division. This permits arbitrary endpoints
  and time windows, including cut events which have a nontrivial
  prescribed letter on each side. Separate from the times and weights.
-/
import FH.SH_BVolume
import FH.SH_BMatch
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset
variable {ι : Type} [Fintype ι] {V : ι → Box} {Q W : Box} {S : Set ℝ}
    {i j k : ι} {e : CutEv} {t : ℝ} {a : Action} {lam : Record}

def event (e : CutEv) : FreeEvent := .move e.xhi e.hor e.a e.b e.a' e.b'

/-- A move from the upper (positive) side of piece i to the lower
(negative) side of piece j. -/
structure Through (V : ι → Box) (i j : ι) (e : CutEv) (t : ℝ) : Prop where
  diff : i ≠ j
  nbr : FH.nbr e.xhi e.hor = e.xlo
  legal : ordMove e.a e.b e.a' e.b' = true
  left : e.xhi ∈ (V i).sites
  right : e.xlo ∈ (V j).sites
  lt : (V i).t0 < t ∧ t < (V i).t1
  rt : (V j).t0 < t ∧ t < (V j).t1

namespace Through
variable (h : Through V i j e t) (D : Dv univ V Q S)
include h D
theorem ok : (event e).ok Q.sites ∧ (event e).isPin = false := by
  unfold event
  rw [FreeEvent.ok, h.nbr]
  exact ⟨⟨(D.sub _ (mem_univ _)).1 h.left, (D.sub _ (mem_univ _)).1 h.right, h.legal⟩, rfl⟩

theorem inside : Q.t0 < t ∧ t < Q.t1 :=
  ⟨lt_of_le_of_lt (D.sub i (mem_univ _)).2.1 h.lt.1, lt_of_lt_of_le h.lt.2 (D.sub i (mem_univ _)).2.2⟩

theorem cr : Cr univ V t (event e) := by
  intro k hk hh
  obtain ⟨hu, ht⟩ := hh
  simp [event, FreeEvent.units, h.nbr] at hu
  exact h.diff ((D.dis _ (mem_univ _) _ hk _ _ h.left h.lt hu.1 ht).trans
    (D.dis _ hk _ (mem_univ _) _ _ hu.2 ht h.right h.rt))

theorem hv_left : hv1 (V i) (t, event e) = [e.actHi t] := by
  have hn : e.xlo ∉ (V i).sites := fun h0 =>
    h.diff (D.dis _ (mem_univ _) _ (mem_univ _) _ _ h0 h.lt h.right h.rt)
  simp [hv1, event, h.lt.1, h.lt.2, h.nbr, h.left, hn, CutEv.actHi, CutEv.fhi]

theorem hv_right : hv1 (V j) (t, event e) = [e.actLo t] := by
  have hn : e.xhi ∉ (V j).sites := fun h0 =>
    h.diff (D.dis _ (mem_univ _) _ (mem_univ _) _ _ h.left h.lt h0 h.rt)
  simp [hv1, event, h.rt.1, h.rt.2, h.nbr, h.right, hn, CutEv.actLo, CutEv.flo]

theorem hv_mem : a ∈ hv1 (V k) (t, event e) ↔
    (k = i ∧ a = e.actHi t) ∨ (k = j ∧ a = e.actLo t) := by
  by_cases h1 : k = i
  · subst k; simp [h.hv_left D, h.diff]
  by_cases h2 : k = j
  · subst k; simp [h.hv_right D, h.diff.symm]
  rw [event, hv1]
  by_cases ht : (V k).t0 < t ∧ t < (V k).t1
  · have hx : e.xhi ∉ (V k).sites := fun h0 =>
      h1 (D.dis _ (mem_univ _) _ (mem_univ _) _ _ h0 ht h.left h.lt)
    have hy : e.xlo ∉ (V k).sites := fun h0 =>
      h2 (D.dis _ (mem_univ _) _ (mem_univ _) _ _ h0 ht h.right h.rt)
    simp [h1, h2, h.nbr, hx, hy]
  · simp [h1, h2, ht]
end Through

/-- A half-action with its foot at the correct site of a face. -/
def Good (W : Box) (a : Action) : Prop :=
  inB W a ∧ a.kind = .half ∧ a.f.temporal = false ∧ |a.u.dn| = 1 ∧
    a.foot = faceFoot a.f a.u.x a.t ∧
    match a.f with
    | .x1lo => a.u.x.1 = W.x1
    | .x1hi => a.u.x.1 = W.x1 + W.L1 - 1
    | .x2lo => a.u.x.2 = W.x2
    | .x2hi => a.u.x.2 = W.x2 + W.L2 - 1
    | .tlo | .thi => False

theorem good_rec (h : ∀ a ∈ lam.acts, Good W a) : WellFormed W lam ∧ ∀ a ∈ lam.acts, a.kind = .half := by
  refine ⟨fun a ha => ?_, fun a ha => (h a ha).2.1⟩
  obtain ⟨⟨hx, h1, h2⟩, -, hf, hn, he, hc⟩ := h a ha
  refine ⟨hx, h1, h2, fun _ => ⟨hf, hn⟩, fun _ => ?_⟩
  generalize a.f = f at he hc ⊢
  cases f <;> first | exact ⟨he, fun _ => hc⟩ | contradiction

theorem good_half (h : WellFormed Q lam) (ha : a ∈ lam.acts) (hk : a.kind = .half) :
    Good Q a := by
  obtain ⟨hx, h1, h2, hg, he⟩ := h a ha
  obtain ⟨hf, hn⟩ := hg hk
  have he := he (by rw [hk]; decide)
  refine ⟨⟨hx, h1, h2⟩, hk, hf, hn, ?_⟩
  generalize a.f = f at he hf ⊢
  cases f <;> first | exact ⟨he.1, he.2 hk⟩ | contradiction

theorem Good.sub (h : Good Q a) (hx : Q.x1 ≤ W.x1) (hy : Q.x2 ≤ W.x2)
    (hx' : W.x1 + W.L1 ≤ Q.x1 + Q.L1) (hy' : W.x2 + W.L2 ≤ Q.x2 + Q.L2)
    (hw : inB W a) : Good W a := by
  obtain ⟨-, hk, hf, hn, he, hc⟩ := h
  refine ⟨hw, hk, hf, hn, he, ?_⟩
  have := mem_s.1 hw.1
  generalize a.f = f at hc ⊢
  cases f <;> simp only at hc ⊢ <;> omega

theorem hv_good (h : (event e).ok Q.sites) (ha : a ∈ hv1 W (t, event e)) : Good W a := by
  have he := h
  rw [event, FreeEvent.ok] at he
  obtain ⟨hn, -, hd⟩ := ordMove_conserves _ _ _ _ he.2.2
  have h1 : |e.a'.n - e.a.n| = 1 := by rcases hd with hh | hh <;> rw [hh] <;> norm_num
  have h2 : |e.b'.n - e.b.n| = 1 := by
    rw [show e.b'.n - e.b.n = -(e.a'.n - e.a.n) by omega, abs_neg]; exact h1
  simp only [event, hv1] at ha
  split at ha
  · rename_i ht
    split at ha
    · rename_i hpos
      obtain rfl := List.mem_singleton.1 ha
      refine ⟨⟨hpos.1, ht⟩, rfl, ?_, h1, rfl, ?_⟩
      · split <;> rfl
      · rw [mem_s, mem_s] at hpos
        cases h : e.hor <;> simp [h, nbr] at hpos ⊢ <;> omega
    · split at ha
      · rename_i hneg
        obtain rfl := List.mem_singleton.1 ha
        refine ⟨⟨hneg.2, ht⟩, rfl, ?_, h2, rfl, ?_⟩
        · split <;> rfl
        · rw [mem_s, mem_s] at hneg
          cases h : e.hor <;> simp [h, nbr] at hneg ⊢ <;> omega
      · simp at ha
  · simp at ha

theorem off_mesh {m n l : ℕ}
    (ht : Q.t0 + l * m < t ∧ t < Q.t0 + l * m + m) : t ∉ Sm3 (coarse Q n m) := by
  rintro ⟨a, -, rfl⟩
  simp only [coarse, mul_one] at ht
  rcases le_or_gt a l with h | h
  · have : (a : ℝ) ≤ l := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · have : (l : ℝ) + 1 ≤ a := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

#print axioms Through.cr
#print axioms Through.hv_mem
#print axioms hv_good
end FH.QG.SH.B
