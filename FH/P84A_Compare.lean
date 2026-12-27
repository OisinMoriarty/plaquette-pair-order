/-
Two-sided seam inequalities for the open densities, at fixed times off the seam.
-/
import FH.P84A_Path
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

variable {B : ℝ}

theorem exp_fee {e x y : ℝ} (r : ℝ≥0∞) (k : e + x ≤ y) :
    er (Real.exp e) * (r * er (Real.exp x)) ≤ r * er (Real.exp y) := by
  rw [mul_left_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr k)) _

theorem comparison (hΦ : FHGR.U.PotOkM ε Φ) (hB : 9 ≤ B)
    (h : Srt L) (ht : ∀ q ∈ L, q.1 ≠ b)
    (ab : a < b) (bc : b < c) (p : joins d b i m k L) (P : Params) :
    er (Real.exp (-(B*d^2))) * density P Φ d a c i k L ≤ pair P Φ d a b c i m k L ∧
    er (Real.exp (-(B*d^2))) * pair P Φ d a b c i m k L ≤ density P Φ d a c i k L := by
  have e := split_actions d h b ht
  have r : run (acts d L) (canonicalWord i) = some (canonicalWord k) := by
    rw [e,FH.Fin.run_append,p.2.first_run]
    exact p.2.last_run
  have vl : legal d (early b L) := fun q hq => p.1 q (List.mem_filter.1 hq).1
  have vr : legal d (late b L) := fun q hq => p.1 q (List.mem_filter.1 hq).1
  have q : pair P Φ d a b c i m k L = er (factor P L) *
      er (Real.exp (price P Φ d a b (canonicalWord i) (acts d (early b L)) +
        price P Φ d b c (canonicalWord m) (acts d (late b L)))) := by
    unfold pair density
    rw [if_pos ⟨vl,p.2.first_run⟩,if_pos ⟨vr,p.2.last_run⟩,factor_cut P ht,
      ENNReal.ofReal_mul (factor_nn _ _),Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl
  have loss := abs_le.mp ((cut_price hΦ p.2 ab bc P d).trans
    (mul_le_mul_of_nonneg_right hB (sq_nonneg _)))
  rw [q,density,if_pos ⟨p.1,r⟩,e]
  constructor <;> exact exp_fee _ (by linarith only [loss.1,loss.2])

theorem density_cut (hd : 0 < d) (hΦ : FHGR.U.PotOkM ε Φ) (hB : 9 ≤ B)
    (h : Srt L) (ht : ∀ q ∈ L, q.1 ≠ b)
    (ab : a < b) (bc : b < c) (P : Params) (i k : PA.KT d) :
    er (Real.exp (-(B*d^2))) * density P Φ d a c i k L ≤ ∑ m, pair P Φ d a b c i m k L := by
  rw [pair_unique h ht]
  by_cases g : density P Φ d a c i k L = 0
  · rw [g,mul_zero]; exact zero_le _
  exact (comparison hΦ hB h ht ab bc (join_of_one hd h ht g) P).1

theorem density_glue (hΦ : FHGR.U.PotOkM ε Φ) (hB : 9 ≤ B)
    (h : Srt L) (ht : ∀ q ∈ L, q.1 ≠ b)
    (ab : a < b) (bc : b < c) (P : Params) (i k : PA.KT d) :
    er (Real.exp (-(B*d^2))) * (∑ m, pair P Φ d a b c i m k L) ≤ density P Φ d a c i k L := by
  rw [pair_unique h ht]
  by_cases g : pair P Φ d a b c i (mid d b i L) k L = 0
  · rw [g,mul_zero]; exact zero_le _
  exact (comparison hΦ hB h ht ab bc (join_of_two h ht g) P).2

#print axioms comparison
#print axioms density_cut
#print axioms density_glue
end FH.P84A
