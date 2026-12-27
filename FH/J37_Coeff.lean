import FH.J36_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J37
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

open FH.J35 (mass bill base cold tariff Op)
open FH.J21 (extra_nn)
open FH.J20 (seen offered)
variable {p : Box × Tile} {ρ μ : ℝ}

open FH.J36 (spill)
variable {Z K : ℝ}


lemma price (k : ℕ) (w : 0 < d) (y : 0 < M) (v : 0 ≤ D) (p : 0 ≤ C)
    (l : (n:ℝ) ≤ M)
    (u : (2*(6*2^k*C))*D*M^14 ≤ 1/128 * d)
    (q : (2*(6*2^k*C))*d^2*M^15 ≤ 1/128 * (a^2*d^3)) :
    2 * ((n:ℝ) * tariff C d D M a k) ≤ 1/64 * ((M^10)⁻¹ * (a^2*d^3)) := by
  have nn : 0 ≤ tariff C d D M a k := by unfold tariff; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l nn)
    (by norm_num : 0 ≤ (2:ℝ))).trans ?_
  rw [mul_left_comm (1/64),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ = (2*(6*2^k*C))*D*M^14*(a^2*d^2) + (2*(6*2^k*C))*d^2*M^15 := by
      unfold tariff; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ a^2*d^2)]

lemma pow (d : ℝ) (v : 0 < d) (a : ℝ) (n : ℕ) :
    d^(a*n) = (d^a)^n := by rw [Real.rpow_mul v.le,Real.rpow_natCast]

end FH.J37
#print axioms FH.J37.price
