/-
Uniform componentwise size, seam count, and prices for the volume and endpoint words.
-/
import FH.C8_Layout
import FH.C8_Outer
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


theorem vol_lower (hq : Near c Q) (hs : 32 * c.k₀ ≤ Q.s) (hk : 0 ≤ c.k₀) :
    Q.s^3 ≤ 2 * Q.vol := by
  have a := abs_le.mp (hq.2.1.trans (min_le_left _ _))
  have b := abs_le.mp (hq.2.2.1.trans (min_le_left _ _))
  have t := abs_le.mp (hq.2.2.2.trans (min_le_left _ _))
  have p : 0 ≤ Q.s := by linarith
  unfold Box.vol
  calc Q.s^3 ≤ 2 * (Q.s * (7/8) * (Q.s * (7/8)) * (Q.s * (7/8))) := by
         nlinarith only [show 0 ≤ Q.s^3 by positivity]
       _ ≤ _ := by gcongr <;> linarith

def seamCost (k : ℕ) : ℝ := (12 * 4 ^ k + 1) * 72
namespace Fit
variable (h : Fit c Q V k)
include h
theorem length : 32 * c.k₀ ≤ V.s := by
  have h0 : 0 < V.s := by linarith [V.hlen, (abs_le.mp h.cube.2.2.2).2]
  exact h.room.trans (div_le_self h0.le (one_le_pow₀ (by norm_num)))

theorem vpos : 1 ≤ V.s := by linarith [h.length,h.k0]

theorem lower : V.s ^ 3 ≤ 2 * Q.vol := by
  have hq := h.same
  rw [←hq]; exact vol_lower h.near (by linarith [h.length]) (by linarith [h.k0])

theorem outer : (Q.L1:ℝ) ≤ 2 * V.s ∧ (Q.L2:ℝ) ≤ 2 * V.s ∧ Q.len ≤ 2 * V.s := by
  have m := h.near
  have a := abs_le.mp (m.2.1.trans (min_le_left _ _))
  have b := abs_le.mp (m.2.2.1.trans (min_le_left _ _))
  have t := abs_le.mp (m.2.2.2.trans (min_le_left _ _))
  exact ⟨by linarith [h.same,h.length,h.vpos],by linarith [h.same,h.length,h.vpos],
    by linarith [h.same,h.length,h.vpos]⟩

theorem word : wordLoss (coreBox V k h.big) ≤ (4 * Real.log 16) * V.s^2 := by
  have hcard := Finset.card_le_card (h.layout.D.sub none (mem_univ _)).1
  change (coreBox V k h.big).sites.card ≤ Q.sites.card at hcard
  have x : ((coreBox V k h.big).sites.card:ℝ) ≤ 4 * V.s^2 := by
    have h1 := h.outer
    calc _ ≤ (Q.sites.card:ℝ) := by exact_mod_cast hcard
         _ = (Q.L1:ℝ) * Q.L2 := by simp [Box.sites]
         _ ≤ (2 * V.s) * (2 * V.s) := mul_le_mul h1.1 h1.2.1 (by positivity) ((Nat.cast_nonneg _).trans h1.1)
         _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right x (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))).trans (le_of_eq (by ring))
end Fit
end FH.C8
#print axioms FH.C8.Fit.word
