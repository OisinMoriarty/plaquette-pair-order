/- Charging the smaller of a tile's width and the common cutoff
   controls the number of patches per dyadic scale. -/
import FH.J34_Slot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J35
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)

open FH.J33 (flag Obs)
variable {f₁ f₂ : Obs Q k cp} {x₁ x₂ : ℝ≥0∞}

def mass (D r : ℝ) := min D r * r^2

lemma area (d : ℝ) (k j : ℕ) :
    ((slots k j).card:ℝ) * (radius d k j)^2 ≤ 6*2^k*d^2 := by
  refine (mul_le_mul_of_nonneg_right (J23.count_slots k j) (sq_nonneg _)).trans_eq ?_
  unfold J23.radius
  rw [mul_comm 3 k, pow_mul, show (4:ℝ) = 2^2 by norm_num,
    ← pow_mul (2:ℝ) 2 j, mul_comm 2 j, pow_mul]
  have p : (2:ℝ)^k ≠ 0 := by positivity
  have q : (2:ℝ)^j ≠ 0 := by positivity
  field_simp

lemma unit (m : 0 ≤ M) (v : 0 < r) (a : ℝ) :
    min D r * (a^2 + M/r) ≤ D*a^2 + M := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg m v.le)).trans_eq
      (mul_div_cancel₀ _ v.ne'))

def tariff (C d D M a : ℝ) (k : ℕ) :=
  (6*2^k*C)*d^2*M^3*(D*a^2+M)

lemma sum_bound (p : 0 < d) (w : 0 ≤ D) (m : 0 ≤ M) (c : 0 ≤ C)
    (a : ℝ) (k j : ℕ) :
    let r := radius d k j
    (∑ _q ∈ slots k j, er (mass D r) * er (bound C M a r)) ≤ er (tariff C d D M a k) := by
  intro r
  have rp : 0 < r := by unfold r J23.radius; positivity
  have mw : 0 ≤ mass D r := by unfold mass; positivity
  have mb : 0 ≤ bound C M a r := by unfold bound; positivity
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul mw,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ = ((slots k j).card:ℝ) * r^2*(C*M^3)*(min D r*(a^2+M/r)) := by
      unfold mass bound; ring
    _ ≤ (6*2^k*d^2)*(C*M^3)*(D*a^2+M) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (area d k j) (by positivity)) (unit m rp a)
        (by positivity) (by positivity)
    _ = tariff C d D M a k := by unfold tariff; ring

end FH.J35
#print axioms FH.J35.sum_bound
