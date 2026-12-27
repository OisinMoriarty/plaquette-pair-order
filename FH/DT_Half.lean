/-
Exponentially weighted crowded-cell count at zero tilt, and the transfer to the half unit ball by doubling the field.
-/
import FH.DT_GenBd
import FH.DT_Tail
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

theorem zero_exp {U : ℝ} (hd : b₀ ∣ m) (hm : 0 < m) (hs : 0 < S.P.σ)
    (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (kb : KBound S.P m (Φp S m) U) (h : Rates S.P m) :
    ZperF S.P (tor Φp S) m 0 (moment S.P m 4) ≤
      er (Real.exp (S.P.p * (m:ℝ)^3 + (U+114)*(m:ℝ)^(2+S.P.σ))) := by
  have h2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  have e : (4:ℝ≥0∞)^(m^2) ≤ er (Real.exp ((m:ℝ)^2*4)) := by
    rw [show (m:ℝ)^2 = ((m^2:ℕ):ℝ) by push_cast; rfl,Real.exp_nat_mul,
      ENNReal.ofReal_pow (Real.exp_pos _).le]
    refine pow_le_pow_left₀ (zero_le _) ?_ _
    exact_mod_cast (show er (4:ℝ) ≤ er (Real.exp 4) from ENNReal.ofReal_le_ofReal
      (by linarith [Real.add_one_le_exp 4]))
  refine (gen_Z hd h2 pf kb).trans
    ((mul_le_mul' e (mul_le_mul_left' (gen_bound h hm hs) _)).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  have w : (m:ℝ)^2 ≤ (m:ℝ)^(2+S.P.σ) := by
    rw [← Real.rpow_natCast (m:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by push_cast; linarith)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  unfold base
  linarith [bd_le hm pf.small]

variable {b : V3_D} {Ψ : ℕ → History → ℝ}

theorem half_term (P : Params) (Ψ : ℕ → History → ℝ)
    (w : Word) (b : V3_D) (m : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    wT P Ψ m b w ev ts * moment P m 8 (tH w ts ev) ≤
      wT P Ψ m ((2:ℝ) • b) w ev ts + wT P Ψ m 0 w ev ts * moment P m 4 (tH w ts ev) := by
  let H := tH w ts ev
  let d := curT P m H
  rcases le_total (total P m H / 8) (dot3_D b d) with u|u
  · refine le_add_right ?_
    have hx : dot3_D ((2:ℝ) • b) d = 2*dot3_D b d := by
      simp only [dot3_D,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    have v : dot3_D b d ≤ dot3_D ((2:ℝ) • b) d + -(total P m H / 8) := by linarith
    refine (mul_le_mul_right' (shift_wT (Φ := Ψ) (w := w) (ev := ev) (ts := ts) v) _).trans (le_of_eq ?_)
    unfold moment
    rw [mul_right_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,ENNReal.ofReal_one,one_mul]
  · refine le_add_left ?_
    have v : dot3_D b d ≤ dot3_D 0 d + total P m H / 8 := by simpa [dot3_D] using u
    refine (mul_le_mul_right' (shift_wT (Φ := Ψ) (w := w) (ev := ev) (ts := ts) v) _).trans (le_of_eq ?_)
    unfold moment
    rw [mul_comm (er _),mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
      show total P m H / 8 + total P m (tH w ts ev) / 8 = total P m (tH w ts ev) / 4 by unfold H; ring]

theorem half_Z (hΨ : MeasT Ψ m) (P : Params) (b : V3_D) :
    ZperF P Ψ m b (moment P m 8) ≤
      Zper P Ψ m ((2:ℝ) • b) + ZperF P Ψ m 0 (moment P m 4) := by
  simp only [← ZperF_one,zperF_eq,mul_one]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_add_left (wT_meas hΨ _ _ ev)]
  exact lintegral_mono fun ts => half_term _ _ _ _ _ _ _
end Charge
end FH.DT
#print axioms FH.DT.Charge.zero_exp
#print axioms FH.DT.Charge.half_Z
