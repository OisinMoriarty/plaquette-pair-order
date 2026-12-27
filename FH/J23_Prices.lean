/- Uniform per-level accounting retaining the exact factor 2⁻ʲ on
   the leading term. -/
import FH.J23_Center
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


def amp (k : ℕ) (F : ℝ) := 6 * (2:ℝ)^k * F

lemma area (k j : ℕ) (d : ℝ) :
    (slots k j).card * radius d k j ^ 2 ≤ 6 * (2:ℝ)^k * d^2 := by
  refine (mul_le_mul_of_nonneg_right (count_slots k j) (sq_nonneg _)).trans_eq ?_
  rw [mul_comm 3 k,pow_mul,show (4:ℝ)^j = (2^j)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
  unfold radius
  field_simp

lemma cost_le (k j : ℕ) {σ F : ℝ} (hd : 0 < d) (hs : 0 ≤ σ) (hF : 0 ≤ F) (a : ℝ) :
    (slots k j).card * tariff σ a F (radius d k j) ≤
      amp k F * ((a^2*d^3)/2^j + d^(2+σ)) := by
  let r := radius d k j
  have p : 0 < r := by unfold r radius; positivity
  have e : r * r^(σ-1) = r^σ := by rw [Real.rpow_sub p,Real.rpow_one];field_simp
  have z : r ≤ d/2^j := div_le_div_of_nonneg_right (div_le_self hd.le
    (one_le_pow₀ (by norm_num))) (by positivity)
  have v : r^σ ≤ d^σ := Real.rpow_le_rpow p.le (radius_le hd.le _ _) hs
  have y : r*a^2 ≤ d/2^j*a^2 := mul_le_mul_of_nonneg_right z (sq_nonneg _)
  unfold tariff
  change (slots k j).card * (r^3 * _) ≤ _
  rw [show r^3 * (F*(a^2+r^(σ-1))) = r^2 * (F * (r*a^2 + r^σ)) by
    rw [← e];ring,← mul_assoc]
  refine le_trans (mul_le_mul (area k j d)
    (mul_le_mul_of_nonneg_left (add_le_add y v) hF) (by positivity) (by positivity)) ?_
  rw [Real.rpow_add hd,Real.rpow_two,amp];exact le_of_eq (by ring)


lemma geom (L N : ℕ) (x : ℝ) (h : 0 ≤ x) :
    ∑ j ∈ Finset.Ico L N, x/2^j ≤ x / 2^L * 2 := by
  have g := summable_geometric_two.sum_le_tsum (Finset.range (N-L)) (fun i _ => by positivity)
  rw [tsum_geometric_two] at g
  rw [Finset.sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g
    (show 0 ≤ x / 2^L by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add,div_pow,one_pow];field_simp

lemma rates (k L N : ℕ) {σ F : ℝ} (hd : 0 < d) (hs : 0 ≤ σ) (hF : 0 ≤ F) (a : ℝ) :
    ∑ j ∈ Finset.Ico L N, (slots k j).card * tariff σ a F (radius d k j) ≤
      amp k F * (a^2*d^3 / 2^L * 2 + N * d^(2+σ)) := by
  refine (Finset.sum_le_sum (fun j _ => cost_le k j hd hs hF a)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (geom L N _ (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))) (by unfold amp;positivity)
  rw [Nat.card_Ico]
  omega

end FH.J23
#print axioms FH.J23.rates
