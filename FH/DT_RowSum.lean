/-
The tree charge, summed across a face level, is an explicit sum of trace observables and the excess incidence on the terminal level.
-/
import FH.DT_RowBound
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

def extra (C : ℝ) (j : ℕ) (Q : Box) (lam : Record) :=
  ∑ T ∈ tilesAt j, excess C Q lam T
theorem extra_nn (C : ℝ) (j : ℕ) (Q : Box) (lam : Record) : 0 ≤ extra C j Q lam :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem width_level {T : Tile} (h : T ∈ tilesAt j) :
    T.width Q = rj Q.s j := by rw [Tile.width,(mem_tilesAt_D.1 h).1,rj]

theorem fee_sum (P : Params) (Q : Box) (lam : Record) (r H : ℝ) (j : ℕ) :
    ∑ T ∈ tilesAt j, fee P Q lam r H T =
      (H+r/rj Q.s j)*trL P (rj Q.s j) j Q lam := by
  rw [trL,Finset.mul_sum]
  exact Finset.sum_congr rfl fun T hT => by rw [fee,tr,width_level hT]

theorem pay_sum (P : Params) (Q : Box) (lam : Record) (r H C : ℝ) (j n : ℕ) :
    ∑ T ∈ tilesAt j, pay P Q lam r H C n T =
      (∑ i ∈ Finset.range (n+1), (H+r/rj Q.s (j+i))*trL P (rj Q.s (j+i)) (j+i) Q lam) +
      2*r*extra C (j+n) Q lam := by
  induction n generalizing j with
  | zero =>
    simp only [pay,Finset.sum_add_distrib,fee_sum,← Finset.mul_sum,extra,
      Nat.zero_add,Finset.sum_range_one,Nat.add_zero]
  | succ n ih =>
    simp only [pay,Finset.sum_add_distrib,fee_sum,split4_sum]
    rw [Finset.sum_range_succ',ih]
    simp only [Nat.add_right_comm j 1, Nat.add_zero]
    simp only [Nat.add_assoc]
    ring

def sumCost (P : Params) (d H C : ℝ) (j n : ℕ) (Q : Box) (lam : Record) :=
  (∑ i ∈ Finset.range (n+1), (H+2^i)*trL P (rj d (j+i)) (j+i) Q lam) +
    2*rj d j*extra C (j+n) Q lam

theorem bs_le (hq : 0 < Q.s) (hl : Q.OnLattice) (hh : 0 < H)
    (ht : TrueTimes lam) (hh₀ : 0 < P.h₀)
    (sm : rest (rj Q.s j) H C n (rj Q.s j) ≤ P.h₀*(rj Q.s j)^3/2) :
    bsL P (rj Q.s j) j Q lam ≤ (2/P.h₀) * sumCost P Q.s H C j n Q lam := by
  have hr : 0 ≤ rj Q.s j := by unfold rj; positivity
  have e (i : ℕ) : rj Q.s j / rj Q.s (j+i) = 2^i := by
    rw [rj,rj,pow_add]; field_simp
  have p := pay_sum P Q lam (rj Q.s j) H C j n
  simp only [e] at p
  rw [sumCost,← p,Finset.mul_sum,bsL,Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  split
  next hf => exact bad_pay hq hl hr hh ht hf (width_level hT) hh₀ sm
  · exact mul_nonneg (by positivity) (pay_nn hq hr hh _ _ _ _ _)

theorem bs_small (hr : 0 ≤ r) (P : Params) (j : ℕ) (Q : Box) (lam : Record) :
    bsL P r j Q lam ≤ 6 * 4^j * r^3 := by
  unfold bsL
  rw [Finset.sum_filter]
  refine le_trans (b := ∑ _T ∈ tilesAt j, r^3) (Finset.sum_le_sum fun T _ => by
    split_ifs <;> first | exact le_rfl | positivity) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_tilesAt j) (by positivity)
end Rows
end FH.DT
#print axioms FH.DT.Rows.bs_le
