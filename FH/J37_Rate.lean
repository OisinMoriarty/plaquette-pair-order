import FH.J37_Coeff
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


lemma clean (R : Run A P₀ c) (j k : ℕ) (u : 0 < U) (p : 0 < H) :
    ∀ᶠ n in atTop, let d := dj (R.D n) j; let P := (R.S n).P; let a := aR P (R.D n)
      2 * bill P d a U H k ≤ 1/64 * J21.budget P a d := by
  let C := coeff U H (tol P₀)
  let K := 2*(6*2^k*C)
  have h := J8.exps R
  have σ := h.2.2.1
  have z := J16.side_growth R j
  have v : 0 < tol P₀ := by
    unfold tol
    rw [← (R.ok 0).same.h₀]
    exact div_pos (R.ok 0).d1.h0pos (by norm_num)
  have cp : 0 < C := J33.coeff_pos u p v
  have kp : 0 < K := by unfold K; positivity
  have f := (R.ok 0).exp.s2
  rw [(R.ok 0).same.ζ,(R.ok 0).same.σ] at f
  have s : P₀.ζ + P₀.σ*14 < 1 := by linarith
  have x : (2:ℝ) + P₀.σ*15 < 3-2*P₀.γ := by linarith [h.2.2.2]
  filter_upwards [J23.dom R j (by positivity) x kp.le (by norm_num : (0:ℝ)<1/128),
    z.eventually (DT.ev_power s K (show (0:ℝ)<1/128 by norm_num)),
    z.eventually (J21.ev_count σ P₀ k), z.eventually (eventually_gt_atTop (0:ℝ))]
    with n q a l dp
  intro d P A
  have b : levels P d k = levels P₀ d k := by unfold levels P; rw [(R.ok n).same.B]
  have e : tol P = tol P₀ := by unfold tol P; rw [(R.ok n).same.h₀]
  have w : d^(-10*P₀.σ) = ((d^P₀.σ)^10)⁻¹ := by
    rw [neg_mul,Real.rpow_neg dp.le,mul_comm (10:ℝ),Real.rpow_mul dp.le]
    norm_cast
  rw [J35.bill,J21.budget,b,e,show P.ζ = P₀.ζ from (R.ok n).same.ζ,
    show P.σ = P₀.σ from (R.ok n).same.σ,w]
  refine price k dp (Real.rpow_pos_of_pos dp _) (Real.rpow_nonneg dp.le _) cp.le l ?_ ?_
  · rw [Real.rpow_add dp, Real.rpow_mul dp.le, Real.rpow_one,← mul_assoc] at a
    norm_cast at a
  · dsimp only at q
    rw [Real.rpow_add dp, Real.rpow_mul dp.le,← mul_assoc] at q
    norm_cast at q

end FH.J37
#print axioms FH.J37.clean
