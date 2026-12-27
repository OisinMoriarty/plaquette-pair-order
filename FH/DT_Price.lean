/-
Uniform rate estimates at and above the crowding threshold. The activation scale min(1,C₀/2) remains valid for all positive C₀.
-/
import FH.DT_Factorial
import FH.DT_Power
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

structure Rates (P : Params) (m : ℕ) : Prop where
  cap : price P m ≤ (m:ℝ)^P.σ
  ln : Real.log m ≤ threshold P m
  gain : ∀ n : ℕ, threshold P m < (n:ℝ) → Real.log (price P m) + 3 ≤ 3/4 * Real.log n

theorem price_ev {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) (ht : 0 < τ) :
    ∀ᶠ d : ℝ in atTop,
      1056 * (τ/2 * Real.exp (20 + 3*Real.sqrt (Real.log d))) ≤ d^σ := by
  let A := Real.log 1056 + Real.log (τ/2) + 20
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2*A/σ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((6/σ)^2)] with d d1 h k
  have d0 : 0 < d := by linarith
  have z := Real.log_nonneg d1
  have y : 3*Real.sqrt (Real.log d) ≤ Real.log d * σ/2 := by
    have h' : 6/σ ≤ Real.sqrt (Real.log d) := Real.le_sqrt_of_sq_le k
    have c := mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ).1 h') (Real.sqrt_nonneg (Real.log d))
    nlinarith [congrArg (fun x => σ*x) (Real.sq_sqrt z)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_rpow d0]
  have l := (div_le_iff₀ hσ).1 h
  unfold A at l
  linarith

theorem rates_ev {P : Params} (hσ : 0 < P.σ) (hC : 0 < P.C₀) :
    ∀ᶠ m : ℕ in atTop, Rates P m := by
  have h : 3*P.σ/2 < 2*P.σ := by linarith
  have k : 0 < min 1 (P.C₀/2) := by positivity
  have l : ∀ᶠ d : ℝ in atTop, 1 + 1 * Real.log d ≤ d^P.σ := ev_ln hσ zero_le_one
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (price_ev hσ P.τ P.hτ),
    tendsto_natCast_atTop_atTop.eventually (ev_power h 1 k),
    tendsto_natCast_atTop_atTop.eventually l,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (24/P.σ))]
    with m m1 pc th lg ln
  have t : (1:ℝ) ≤ m := by exact_mod_cast m1
  have z : (0:ℝ) < m := by linarith
  have b : (m:ℝ)^(3*P.σ/2) ≤ threshold P m := by rw [one_mul] at th; exact th
  have c : price P m ≤ (m:ℝ)^P.σ := pc
  refine ⟨c,?_,?_⟩
  · exact (show Real.log m ≤ (m:ℝ)^P.σ by linarith).trans
      ((Real.rpow_le_rpow_of_exponent_le t (show P.σ ≤ 3*P.σ/2 by linarith)).trans b)
  · intro n hn
    have e := Real.log_le_log (price_pos _ _) c
    have f := Real.log_le_log (by positivity) (b.trans hn.le)
    rw [Real.log_rpow z] at e f
    linarith [(div_le_iff₀ hσ).1 ln]

theorem rates_same (hs : StateOk P₀ c S) (h : Rates P₀ m) : Rates S.P m := by
  have p : price S.P m = price P₀ m := by rw [price,price,rate,rate,hs.same.τ]
  have q : threshold S.P m = threshold P₀ m := by rw [threshold,threshold,hs.same.σ,hs.same.C₀]
  exact ⟨by rw [p,hs.same.σ]; exact h.cap,by rw [q]; exact h.ln,by rw [p,q]; exact h.gain⟩

theorem rates_uniform (P₀ : Params) (c : DConst) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ S, StateOk P₀ c S → Rates S.P m := by
  by_cases h : ∃ S, StateOk P₀ c S
  swap
  · exact ⟨0,fun _ _ S u => False.elim (h ⟨S,u⟩)⟩
  obtain ⟨S,hs⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (rates_ev (P := P₀)
    (hs.same.σ ▸ hs.exp.σpos) (hs.same.C₀ ▸ hs.d1.C0pos))
  exact ⟨N,fun m hm _ hs => rates_same hs (hN m hm)⟩
end Charge
end FH.DT
#print axioms FH.DT.Charge.rates_uniform
