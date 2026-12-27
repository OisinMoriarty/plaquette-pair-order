/-
FH.Ins_Sum. Absolute convergence and the incidence cost of the new marker list, including exterior markers.
-/
import FH.Ins_Marks
import FH.Ins_Hist
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.HX.Sh FH.DT
variable {a b : List Timed} {Φ : MPot} {ε : ℝ}

theorem summable (pf : U.PotOkM ε Φ) (Q : Box) (e : Ext) (h : History) (m : Marks) :
    Summable fun X => if sel Q e X then Φ X h m else 0 := by
  obtain ⟨β,b,i⟩ := pf.norm
  have hn (X) : 0 ≤ β X := (abs_nonneg _).trans (b X h m)
  have hb : Summable (hit (bxc Q) β) := (supp_sum hn i (bxc Q)).1
  refine Summable.of_norm_bounded hb fun X => ?_
  rw [Real.norm_eq_abs]
  split_ifs with hs
  · rcases X.eq_empty_or_nonempty with rfl|hX
    · rw [pf.empty,abs_zero]; exact hit_nn hn _ _
    · rw [DT.hit,if_pos (sel_cells hs hX)]; exact b X h m
  · rw [abs_zero]; exact hit_nn hn _ _

theorem loss (pf : U.PotOkM ε Φ) (Q : Box) (e : Ext) (G L : Graph)
    (m : Marks) {h h' : History} (p : ∀ X, AgreeOn X h h') :
    (∑' X, if sel Q e X then Φ X h (m ++ G.marks) else 0) -
    (∑' X, if sel Q e X then Φ X h' (m ++ (join G L).marks) else 0) ≤
      2 * ((mt L.marks).card * ε) := by
  obtain ⟨β,b,i⟩ := pf.norm
  have hn (X) : 0 ≤ β X := (abs_nonneg _).trans (b X h m)
  obtain ⟨sb,lb⟩ : Summable (hit (mt L.marks) β) ∧ ∑' X, hit (mt L.marks) β X ≤ (mt L.marks).card * ε :=
    supp_sum hn i _
  have u := summable pf Q e h (m ++ G.marks)
  have v := summable pf Q e h' (m ++ (join G L).marks)
  rw [← u.tsum_sub v]
  refine le_trans ((u.sub v).tsum_le_tsum ?_ (sb.mul_left 2)) ?_
  · intro X
    have z := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hit_nn hn (mt L.marks) X)
    split_ifs with hs
    swap
    · rw [sub_zero]; exact z
    unfold DT.hit
    split_ifs with hv
    · linarith [(abs_le.mp (b X h (m ++ G.marks))).2,(abs_le.mp (b X h' (m ++ (join G L).marks))).1]
    · rw [pf.reads _ _ _ _ _ (p X) (marks_read G m hv),sub_self,mul_zero]
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left lb (by norm_num)
#print axioms loss
end FH.Ins
