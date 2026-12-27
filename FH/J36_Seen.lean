import FH.J36_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J36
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
open FH.J21 (budget number test factor extra_nn)
open FH.J20 (seen offered)
variable {p : Box × Tile} {ρ μ : ℝ}


lemma bound_seen {i : Draw Q.s k cp} (s : Frame P₀ c S Q a b lam C k cp U)
    (reg : J20.Valid Q.L1 ℓ) (hr : Real.exp 1 ≤ threshold S.P Q.L1)
    (h : er (1/tol S.P) * J21.test S.P Q a k cp o i θ ℓ < 1) :
    3*Q.s^S.P.ζ * ((J21.number S.P Q.s k:ℝ) * seen S.P Q k cp o i ℓ) ≤
      J21.budget S.P a Q.s * tol S.P := by
  have z := s.room.1
  have y := s.ap
  have d := (tolerance s).1
  have bu : 0 < J21.budget S.P a Q.s := by unfold J21.budget; positivity
  have h' := (mul_le_mul_left'
    (mul_le_mul_left' (J20.seen_le reg hr o i) (er (J21.factor S.P a Q.s k)))
    (er (1/tol S.P))).trans_lt h
  rw [J21.factor,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_one,div_mul_eq_mul_div,one_mul,div_lt_iff₀ d,one_mul,
    div_mul_eq_mul_div,div_lt_iff₀ bu,mul_assoc,mul_comm (tol S.P)] at h'
  exact h'.le

end FH.J36
#print axioms FH.J36.bound_seen
