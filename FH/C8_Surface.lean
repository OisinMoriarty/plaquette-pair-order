/-
Surface bound for the actual cells including the fitted outer layer and the single core.
-/
import FH.C8_Vol
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}


theorem size_bx {G : Gd} {lo hi : N3} (h : G.Ok Q 16) (hl : ∀ i, lo i < hi i ∧ hi i ≤ G.M)
    (s : ℝ) (ph : Phase) :
    let W := G.bx ph s lo hi
    1 ≤ W.len ∧ (W.L1:ℝ) ≤ Q.L1 ∧ (W.L2:ℝ) ≤ Q.L2 ∧ W.len ≤ Q.len := by
  let W := G.bx ph s lo hi
  have mono (d : Fin 3) : G.P d (hi d * G.R) - G.P d (lo d * G.R) ≤ G.P d G.N - G.P d 0 := by
    refine sub_le_sub (h.le d (hl d).2 le_rfl) ?_
    simpa only [zero_mul] using h.le d (Nat.zero_le _) ((hl d).1.le.trans (hl d).2)
  obtain ⟨x,y,t,_⟩ := bx_x (ph := ph) (s := s) h hl
  have x0 : G.X 0 (lo 0 * G.R) = W.x1 := rfl
  have y0 : G.X 1 (lo 1 * G.R) = W.x2 := rfl
  change 1 ≤ W.len ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have l := Nat.mul_lt_mul_of_pos_right (hl 2).1 h.R0
    have a := (h.gr 2).gap _ (l.trans_le (mulR h (hl 2).2))
    have m := a.trans ((h.gr 2).mono l (mulR h (hl 2).2))
    change G.T _ + 16 ≤ G.T _ at m
    linarith
  · have a : (G.X 0 (hi 0 * G.R):ℝ) - G.X 0 (lo 0 * G.R) ≤ (G.X 0 G.N:ℝ) - G.X 0 0 := mono 0
    rw [← x, x0, h.x0, h.x1] at a
    simpa [W] using a
  · have a : (G.X 1 (hi 1 * G.R):ℝ) - G.X 1 (lo 1 * G.R) ≤ (G.X 1 G.N:ℝ) - G.X 1 0 := mono 1
    rw [← y, y0, h.y0, h.y1] at a
    simpa [W] using a
  · have a : G.T _ - G.T _ ≤ G.T _ - G.T _ := mono 2
    rw [← t,h.t0,h.t1] at a
    simpa [Box.t1] using a

theorem Fit.seams_bound (h : Fit c Q V k) :
    (((∑ i, (bdC (boxes Q V k h.big i)).card : ℕ)):ℝ) ≤ seamCost k * V.s^2 := by
  have hc := h.count
  have hh : (Fintype.card (Option (Jx k)) : ℝ) ≤ 12 * 4 ^ k + 1 := by
    rw [Fintype.card_option]
    exact_mod_cast Nat.add_le_add_right hc 1
  rw [Nat.cast_sum]
  calc _ ≤ ∑ _ : Option (Jx k), 18 * (2 * V.s)^2 := by
         refine sum_le_sum fun o _ => ?_
         have d := size_bx h.ok ((fam (n := 2 ^ k) (by have := h.num;omega)).lt o (mem_univ _))
           (scales V k h.big o) V.ph
         rw [← congrFun (box_eq Q V k h.big) o]
         exact bdC_le d.1 (d.2.1.trans h.outer.1) (d.2.2.1.trans h.outer.2.1) (d.2.2.2.trans h.outer.2.2)
       _ ≤ _ := by
         rw [sum_const,card_univ,nsmul_eq_mul]
         exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 18 * (2*V.s)^2)).trans
           (le_of_eq (by unfold seamCost;ring))
end FH.C8
#print axioms FH.C8.Fit.seams_bound
