/-
FH.W8_Test5. The test 5 cost is at most 192 times the standard
surface error for the balanced word.
-/
import FH.W8_Bad
import FH.SH_Sum
open scoped ENNReal
noncomputable section
namespace FH.W8
open FH
variable {P : Params} {Q : Box} {T : Tile}

theorem test5_tile (h : Setup P Q) (hp : 0 < P.σ) (ht : T ∈ allTiles P.B Q) :
    (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
      hfun (flux P Q (ends P Q) T / T.width Q ^ 2) ≤
        (16 * Q.s ^ P.σ) * (1 / T.width Q) := by
  have w : 1 ≤ T.width Q := le_trans (by linarith [h.B]) (h.width ht)
  have t : 1 ≤ Q.s := le_trans (by linarith [h.B]) h.bs
  have p : 0 < T.width Q := zero_lt_one.trans_le w
  have s : 0 < Q.s := zero_lt_one.trans_le t
  have k := (mem_tilesAt_D.mp (mem_allTiles ht).2).2
  have f := flux_err h.ν h.near.1 k.1 k.2
  have l : flux P Q (ends P Q) T ^ 2 ≤ 16 := by nlinarith [sq_abs (flux P Q (ends P Q) T), abs_nonneg (flux P Q (ends P Q) T)]
  calc
    _ ≤ Q.s ^ P.σ * T.width Q ^ 3 * (flux P Q (ends P Q) T / T.width Q ^ 2)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (div_le_self s.le w) hp.le) (by positivity))
        (min_le_left _ _) (by positivity) (by positivity)
    _ = (flux P Q (ends P Q) T ^ 2 * Q.s ^ P.σ) * (1 / T.width Q) := by field_simp
    _ ≤ _ := by gcongr

theorem test5_ok (h : Setup P Q) (hp : 0 < P.σ)
    (e : 192 * Q.s ^ (2 + P.σ) ≤ TT P ⊤ Q.s) :
    test5 P (tolD17 P 1) ⊤ Q (ends P Q) := by
  have s : 0 < Q.s := lt_of_lt_of_le (by linarith [h.B]) h.bs
  have a := amp_pos P ⊤ s
  have t : 0 < TT P ⊤ Q.s := by unfold TT; positivity
  have hB : 1 ≤ P.B := by exact_mod_cast (by linarith [h.B] : 1 ≤ (P.B:ℝ))
  unfold test5
  rw [div_le_iff₀ t]
  change _ ≤ 1 * TT P ⊤ Q.s
  rw [one_mul]
  refine (Finset.sum_le_sum (fun _ ht => test5_tile h hp ht)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (FH.QG.SH.unit_cost hB h.bs) (by positivity)).trans ?_
  rw [Real.rpow_add s,Real.rpow_two] at e
  linarith

#print axioms test5_ok
end FH.W8
