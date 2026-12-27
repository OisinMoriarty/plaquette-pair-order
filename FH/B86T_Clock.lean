import FH.B86T_Tail
open Filter Topology Real
noncomputable section
namespace FH.B86T
open FH.HR

variable {C v R r D A B q δ : ℝ} {k : ℕ}
def clockC (r B : ℝ) := max (B+1) (budget r)

theorem small (hr : 1 < r) (ha : Large (budget r * A) q 3 R) (hb : 0 ≤ B)
    (hd : 0 ≤ δ) (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ j ∈ S, f j ≤ δ * (A * (R*r^j)^q) * exp (B * (R*r^j)^(3:ℝ))) :
    ∑ j ∈ S with R*r^j ≤ |log δ|^((1:ℝ)/4), f j ≤
    if R ≤ |log δ|^((1:ℝ)/4) then δ * exp (clockC r B * |log δ|^((3:ℝ)/4)) else 0 := by
  let X := |log δ|^((1:ℝ)/4)
  let T := S.filter fun j => R*r^j ≤ X
  split
  · let M := δ * exp (clockC r B * |log δ|^((3:ℝ)/4))
    have hm : 0 ≤ M := by unfold M; positivity
    have hbud : 0 < budget r := zero_lt_one.trans_le (budget_one hr)
    apply le_of_mul_le_mul_left _ hbud
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ T, M * (r⁻¹)^j := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hs, hx⟩ := Finset.mem_filter.mp hj
        let x := R*r^j
        have hx0 : 0 ≤ x := zero_le_one.trans (ha.1.trans (radius ha.1 hr j))
        have h1 := major ha hr j (show (0:ℝ) ≤ x^(3:ℝ) by positivity)
        rw [neg_zero, zero_div, exp_zero, one_mul] at h1
        have h2 : (B+1)*x^(3:ℝ) ≤ clockC r B * |log δ|^((3:ℝ)/4) := by
          apply mul_le_mul (le_max_left _ _) _ (by positivity) ((by linarith : 0 ≤ B+1).trans (le_max_left _ _))
          calc
            _ ≤ X^(3:ℝ) := rpow_le_rpow hx0 hx (by norm_num)
            _ = _ := by unfold X; rw [← rpow_mul (abs_nonneg _)]; norm_num
        calc
          _ ≤ budget r * (δ * (A * x^q) * exp (B * x^(3:ℝ))) :=
            mul_le_mul_of_nonneg_left (hf j hs) hbud.le
          _ = δ * exp ((B+1)*x^(3:ℝ)) * (budget r * A * x^q * exp (-(x^(3:ℝ)))) := by
            rw [show B * x^(3:ℝ) = (B+1)*x^(3:ℝ) + -(x^(3:ℝ)) by ring, exp_add]; ring
          _ ≤ δ * exp ((B+1)*x^(3:ℝ)) * (r⁻¹)^j :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h2) hd)
            (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
      _ ≤ budget r * M := by
        rw [← Finset.mul_sum, mul_comm (budget r)]
        exact mul_le_mul_of_nonneg_left ((geom hr).sum_le_tsum T
          (fun _ _ => pow_nonneg (inv_nonneg.mpr (by linarith)) _)) hm
  · rename_i hn
    have ht : T = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
      hn ((radius ha.1 hr j).trans (Finset.mem_filter.mp hj).2)
    change ∑ j ∈ T, f j ≤ 0
    rw [ht, Finset.sum_empty]

theorem clock (hr : 1 < r) (hv : 0 < v) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (ha : Large (budget r * A) q 3 R) (h : Large C (D+9+k) v R)
    (hd : 0 ≤ δ) (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ j ∈ S, f j ≤ δ * (A * (R*r^j)^q) * exp (B * (R*r^j)^(3:ℝ)))
    (hg : ∀ j ∈ S, f j ≤ term C (D+9+k) v r R 0 j) :
    ∑ j ∈ S, f j ≤ varpi (clockC r B) (1/2) v (dlt C D v r R 0 k) R δ := by
  let X := |log δ|^((1:ℝ)/4)
  let T := S.filter fun j => ¬R*r^j ≤ X
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => R*r^j ≤ X), varpi]
  apply add_le_add (small hr ha hb hd S f hf)
  apply le_min
  · exact le_trans (Finset.sum_le_sum fun j hj => hg j (Finset.mem_filter.mp hj).1)
      ((series hc hv hr h 0).1.sum_le_tsum T fun j _ => term_nn hc h.1 hr 0 j)
  · let M := exp (-((1/2) * |log δ|^(v/4)))
    have hm : 0 ≤ M := (exp_pos _).le
    calc
      _ ≤ ∑ j ∈ T, M * (r⁻¹)^j := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hs, hx⟩ := Finset.mem_filter.mp hj
        apply (hg j hs).trans
        rw [term, if_pos (Nat.zero_le _)]
        have hy : |log δ|^(v/4) ≤ (R*r^j)^v := by
          rw [show v/4 = 1/4*v by ring, rpow_mul (abs_nonneg _)]
          exact rpow_le_rpow (by positivity) (le_of_not_ge hx) hv.le
        unfold M
        rw [show -(1/2 * |log δ|^(v/4)) = -(|log δ|^(v/4))/2 by ring]
        exact major h hr j hy
      _ ≤ clockC r B * M := by
        rw [← Finset.mul_sum, mul_comm (clockC r B)]
        exact mul_le_mul_of_nonneg_left (((geom hr).sum_le_tsum T
          (fun _ _ => pow_nonneg (inv_nonneg.mpr (by linarith)) _)).trans (le_max_right _ _)) hm
#print axioms small
#print axioms clock
end FH.B86T
