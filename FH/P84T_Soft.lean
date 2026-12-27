/-
What the torus cuts use of the potential. At a field y the actual prefix has
no reflection and no reversal symmetry, so `PotOkM` is not available there.
Norm, support and even translations are, for all y and g.
-/
import FH.P84T_Periodic
import FH.RCB_Local
open MeasureTheory
noncomputable section
namespace P84T
open FH FH.HX.Cu Classical

structure Soft (ε : ℝ) (Φ : FHG.MPot) : Prop extends FH.RiskC.Weak ε Φ where
  periods : ∀ (a : Site) (j : ℤ) X h m, Even a.1 → Even a.2 →
    Φ (shiftCells a j X) (h.shift a j) (m.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + j)) = Φ X h m

variable {ε : ℝ} {Φ : FHG.MPot}
theorem Soft.of (h : FHGR.U.PotOkM ε Φ) : Soft ε Φ :=
  ⟨⟨⟨h.reads,h.meas,h.empty,h.conn⟩,h.norm,h.small⟩,h.periods⟩

theorem Soft.sum_ok (p : Soft ε Φ) (T : Finset Cell) (h : History) (m : FHG.Marks)
    (c : Finset Cell → ℝ) (c1 : ∀ X, |c X| ≤ 1)
    (c2 : ∀ X, X.Nonempty → c X ≠ 0 → ∃ z ∈ T, z ∈ X) : Summable fun X => c X * Φ X h m := by
  obtain ⟨β,b,u⟩ := p.norm
  have b₀ X := (abs_nonneg _).trans (b X h m)
  obtain ⟨s,-⟩ := FH.HX.Sh.supp_sum b₀ u T
  refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun X => ?_) s).of_abs
  by_cases e : c X * Φ X h m = 0
  · rw [e,abs_zero]
    split
    · exact b₀ _
    exact le_rfl
  have n : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact e (by rw [p.empty,mul_zero])
  rw [if_pos (c2 X n (left_ne_zero_of_mul e)),abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (c1 X)).trans (b _ _ _)

open FH.R6 FH.HI FH.PA in
theorem model_soft {D : Local} {b : SBas D} {cst : CstF} {F : FHG.Fix3} {q : FHG.Par}
    {μ g : ℝ} {k : ℕ} {y : FHG.Fld}
    (w : FH.RiskC.Weak ε ((FH.P.modelP D (prefB D b cst)).pref F q μ k y g)) :
    Soft ε ((FH.P.modelP D (prefB D b cst)).pref F q μ k y g) :=
  ⟨w,fun a j X h m e f => prefB_periods k y g a j X h m e f⟩

#print axioms Soft.sum_ok
#print axioms model_soft
end P84T
