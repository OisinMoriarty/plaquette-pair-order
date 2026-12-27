/- Geometry and finite-size error budgets for an interior test box. -/
import FH.J11_Chernoff
import FH.J10_Average
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FH.DR FH.J9 FH.J8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {R : Run A P₀ c}
    {z v x : V3_D} {t δ ε : ℝ}


lemma subvol {r D : ℝ} (g : Layout Q B r D) : B.vol ≤ Q.vol := by
  rw [← sub_nonneg,← other_vol g]
  exact Finset.sum_nonneg fun _ _ => F8.volume_nn _

lemma scales (R : Run A P₀ c) (j k : ℕ) (he : 0 < ε) :
    ∀ᶠ n in atTop, let S := R.S n; let D := R.D n; let Q := Qj D j
    let r := floorSize Q.s k
    (∀ B, FHGR.InB Q B r → Layout Q B r D) ∧ radius j k * D ≤ r ∧
    J9.fee j ε * TR S.P D ≤ ε/100 * (aR S.P D ^ 2 * Q.vol) := by
  filter_upwards [side_est R j 0 0 one_pos,J10.distance R j k,
    R.top.eventually (FHGR.DN_low j)] with n h far lo
  rw [DN_eq] at lo
  intro S D Q r
  obtain ⟨_,eq,w,vol⟩ := exact_origin h.1
  have u := w.le.trans h.2.1
  have hd := zero_lt_one.trans_le (R.one n)
  refine ⟨fun _ i => ⟨i,le_trans (by norm_num : (1:ℝ) ≤ 16) far.le,u,u,
      (FH.KQ.cb_len h.1).le.trans h.2.1⟩,?_,?_⟩
  · unfold r Q
    rw [floorSize,eq,radius,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right lo (by positivity)
  · have a : ratio j * R.D n ≤ side (R.D n) j := by
      rw [ratio,div_mul_eq_mul_div,one_mul]
      exact le_trans (div_le_div_of_nonneg_left hd.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))) lo
    have cube := pow_le_pow_left₀ (show 0 ≤ ratio j * R.D n by
      have := ratio_pos j; positivity) a 3
    rw [mul_pow] at cube
    unfold J9.fee TR Q D
    rw [vol]
    linarith only [mul_le_mul_of_nonneg_left cube
      (show 0 ≤ aR S.P (R.D n)^2 * ε by positivity)]

lemma arith {p r r' u g a X Y E C : ℝ}
    (ht : 0 < t) (hd : 0 < δ) (hy : 0 ≤ Y) (hl : Y ≤ X)
    (slope : r' ≤ r + t * (u + δ/2))
    (val : r - t*δ/8 ≤ g)
    (cost : E ≤ (t*δ/8)/100 * (a^2*X)) (se : C + 5 ≤ E) :
    (p+a^2*r)*X + ((p+a^2*r')-(p+a^2*r))*Y + 27*E + C ≤
      (a*t)*(a*Y*u + δ*a*X) + (p*X + a^2*X*(g-t*δ/8) - 1) := by
  have hx := hy.trans hl
  linarith only [cost,se,mul_le_mul_of_nonneg_left slope (show 0 ≤ a^2*Y by positivity),
    mul_le_mul_of_nonneg_left val (show 0 ≤ a^2*X by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ a^2*t*δ by positivity),
    show 0 ≤ a^2*t*δ*X by positivity]

end FH.J11
#print axioms FH.J11.scales
#print axioms FH.J11.arith
