/-
FH.Y7_Box. All support sums, even with a fixed exterior and arbitrary external marks.
-/
import FH.Y7_Tail
import FH.Gc7_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.C FH.R6 Classical
local notation "er" => ENNReal.ofReal
open FH FH.HX.Cu FH.BR FH.C13 FHG FHGR.U FHGR.U.W FHGR.U.X
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {D C μ m g s₀ C₁₇ CK Cl Cy u a b ε : ℝ} {j J i d : ℕ} {y : FHG.Fld}
    {Φ Ψ Υ : FHG.MPot} {Q : Box}

theorem seen (h : Tm7.norm ε Φ) (x : History) (mk : FHG.Marks) :
    LocalBound ε (fun X => |Φ X x mk|) := by
  obtain ⟨A,r,t⟩ := h
  have a := LocalBound.of_weighted (fun X => (abs_nonneg _).trans (r X x mk)) t
  exact ⟨fun _ => abs_nonneg _,fun z T p => (Finset.sum_le_sum fun X _ => r X x mk).trans (a.2 z T p)⟩

theorem FDiff.box (a : FDiff b Φ Ψ) (hn : Tm7.norm ε Φ) (hn' : Tm7.norm ε Ψ)
    (h0 : ∀ h m, Φ ∅ h m = 0) (h1 : ∀ h m, Ψ ∅ h m = 0)
    (ext : FHG.ExtM) (mk : FHG.Marks) (x : History) :
    |FHG.PhiOnM Φ Q ext mk x - FHG.PhiOnM Ψ Q ext mk x| ≤ ((cellsOf Q).card:ℝ)*b := by
  rw [view_eq,view_eq]
  have p : LocalBound ε (fun X => |view Φ ext x mk X|) := seen hn _ _
  have r : LocalBound ε (fun X => |view Ψ ext x mk X|) := seen hn' _ _
  have t : LocalBound b (fun X => |view Φ ext x mk X-view Ψ ext x mk X|) :=
    ⟨fun _ => abs_nonneg _,a _ _⟩
  have v := comparison (p:=sl Q ext) (U:=cellsOf Q) (T:=∅) (f:=view Φ ext x mk) (g:=view Ψ ext x mk)
    p r t (fun _ => le_rfl) (fun _ => le_rfl)
    (fun X k z => sl_meets k (fun e => by subst X; simp [view,h0,h1] at z)) (fun _ _ _ => le_rfl)
  simpa using v

theorem to_area (p : FDiff (u^(-(2:ℝ))) Φ Ψ) (hn : Tm7.norm ε Φ) (hn' : Tm7.norm ε Ψ)
    (h0 : ∀ h m, Φ ∅ h m = 0) (h1 : ∀ h m, Ψ ∅ h m = 0)
    (hq : Q.IsCube) (hs : Q.s = u) (hu : 256 ≤ u)
    (ext : FHG.ExtM) (mk : FHG.Marks) (x : History) :
    |FHG.PhiOnM Φ Q ext mk x - FHG.PhiOnM Ψ Q ext mk x| ≤ u^2+1 := by
  have sz := FH.BP.size_vol (FH.BP.sized hq (by linarith))
  rw [hs] at sz
  have v := (Tm7.cube_cells hq).trans (mul_le_mul_of_nonneg_left sz (show 0 ≤ (3:ℝ) by norm_num))
  refine (p.box hn hn' h0 h1 ext mk x).trans ?_
  have u0 : 0 < u := by linarith
  rw [Real.rpow_neg u0.le,Real.rpow_two,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact v.trans (by
    calc 3 * (8*u^3) = (24*u)*u^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

#print axioms to_area
end FH.Y7
