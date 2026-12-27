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


lemma gap (p : 1 < d) (u : d ≤ D) (γ : 0 < P.γ) (σ : 0 < P.σ)
    (eq : 3 - 2*P.γ ≤ 3*P.ζ) :
    J21.budget P (aR P D) d < (d^P.ζ)^3 := by
  have v : 0 < d := by linarith
  have Dp : 0 < D := v.trans_le u
  have cmp : D^(-P.γ) ≤ d^(-P.γ) :=
    Real.rpow_le_rpow_of_nonpos v u (by linarith)
  unfold J21.budget aR
  calc
    _ ≤ d^(-10*P.σ) * ((d^(-P.γ))^2*d^3) := by gcongr
    _ = d^(-10*P.σ + (-P.γ)*2 + 3) := by
      rw [Real.rpow_add v,Real.rpow_add v,Real.rpow_mul v.le (-P.γ) 2]
      norm_cast
      ring
    _ < d^(P.ζ*3) := Real.rpow_lt_rpow_of_exponent_lt p (by linarith)
    _ = _ := by rw [Real.rpow_mul v.le]; norm_cast

lemma separated (R : Run A P₀ c) (eq : P₀.ζ = 1-P₀.θ₁/2) (j : ℕ) :
    ∀ᶠ n in atTop, let d := dj (R.D n) j; let P := (R.S n).P
      J21.budget P (aR P (R.D n)) d < (d^P.ζ)^3 := by
  filter_upwards [(J16.side_growth R j).eventually (eventually_gt_atTop (1:ℝ)),
    J8.side_est R j 0 0 one_pos] with n p v
  have ex := (R.ok n).exp
  have u := (FH.R8.Q.exact_origin v.1).2.1
  refine gap p (u.le.trans v.2.1) (ex.θpos.trans ex.θγ) ex.σpos ?_
  rw [← (R.ok n).same.ζ,← (R.ok n).same.θ₁] at eq
  linarith [ex.θγ,ex.θpos]

end FH.J37
#print axioms FH.J37.separated
