/-
FH.BP_Series. Summing the rates of all words in the finite event alphabet gives a geometric series after damping.
-/
import FH.BP_Simplex
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.BR
variable {P : Params} {Q : Box} {b : Fin 3 → ℝ} {l q : ℝ} {L : List ℝ}

def rates (P : Params) (b : Fin 3 → ℝ) (Q : Box) {n : ℕ} (ev : Fin n → FreeEvent) :=
  er (∏ i, B.okRate P b Q (ev i))

theorem rates_ne (P : Params) (b : Fin 3 → ℝ) (Q : Box) {n : ℕ} (ev : Fin n → FreeEvent) :
    rates P b Q ev ≠ ⊤ := ENNReal.ofReal_ne_top

theorem rate_sum (P : Params) (b : Fin 3 → ℝ) (Q : Box) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, rates P b Q ev) = er (B.totRate P b Q ^ n) := by
  classical
  let F := evs Q.sites
  have r0 := okRate_nonneg P b Q
  have hz : ∀ ev ∉ F, B.okRate P b Q ev = 0 := fun ev h => by
    unfold B.okRate;rw [if_neg fun h' => h (ok_mem h')]
  have ht : B.totRate P b Q = ∑ ev ∈ F, B.okRate P b Q ev := tsum_eq_sum hz
  unfold rates
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => F)]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun ev _ => Finset.prod_nonneg fun i _ => r0 _,
      Finset.sum_prod_piFinset F fun _ ev => B.okRate P b Q ev,← ht,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  · intro ev hev
    obtain ⟨i, hi⟩ : ∃ i, ev i ∉ F := by
      by_contra h;push_neg at h;exact hev (Fintype.mem_piFinset.2 h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)]
    simp

theorem tot_nn (P : Params) (b : Fin 3 → ℝ) (Q : Box) : 0 ≤ B.totRate P b Q :=
  tsum_nonneg (okRate_nonneg P b Q)

theorem E_nat (n : ℕ) : E n = E 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,E_add,ih,pow_succ]

theorem geo : (∑' n : ℕ, er (1/2) ^ n) ≤ E 1 := by
  have h : Summable (fun n : ℕ => ((1:ℝ)/2)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← show (∑' n : ℕ, er ((1/2:ℝ)^n)) = ∑' n : ℕ, er (1/2) ^ n from
    tsum_congr fun n => ENNReal.ofReal_pow (by norm_num) _]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
  linarith only [Real.add_one_le_exp 1]

theorem contract (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) :
    er (B.totRate P b Q) * E 1 * er (scale q l L) ≤ er (1/2) := by
  have tn := tot_nn P b Q
  have sc : 0 ≤ scale q l L := by unfold scale; positivity
  have e : scale q l L * l ≤ 2 := by
    unfold scale
    rw [add_mul,add_mul,div_mul_cancel₀ _ hl.ne']
    linarith only [small]
  unfold E
  rw [← ENNReal.ofReal_mul tn,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have k := mul_le_mul_of_nonneg_left exp_one_le tn
  linarith only [mul_le_mul_of_nonneg_right large sc,mul_le_mul_of_nonneg_right k sc,e]

#print axioms rate_sum
#print axioms geo
#print axioms contract
end FH.BP
