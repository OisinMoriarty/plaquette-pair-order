/-
Uniform thresholds for count, plane, cyclic gap and crowded-cell estimates at all positive scales.
-/
import FH.DT_Test7
import FH.DT_Plane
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

variable {σ η R d T : ℝ} {P P₀ : Params} {c : DConst}

theorem aperture_ev (hσ : 0 < P.σ) (hk : 0 < P.K) (C : ℝ) (hη : 0 < η) :
    ∀ᶠ d : ℝ in atTop, 8*qpr P d*(C*d^3) ≤ η := by
  let k := (2 * (P.K:ℝ)^2)^(-(4*P.σ))
  have k0 : 0 < k := by unfold k; positivity
  have l := ev_ln (show 0 < 4*P.σ by positivity) (show 0 ≤ 4/k by positivity)
  filter_upwards [eventually_gt_atTop 0,l,eventually_ge_atTop (8*|C|/η)] with d d0 lg h
  have kl : 4 * Real.log d ≤ k * d^(4*P.σ) := by
    rw [div_mul_eq_mul_div] at lg
    have q : 4 * Real.log d / k ≤ d^(4*P.σ) := by linarith
    rwa [div_le_iff₀' k0] at q
  have u : qpr P d ≤ 1/d^4 := by
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg kl)) (le_of_eq ?_)
    rw [Real.exp_neg,show 4 * Real.log d = Real.log (d^4) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity),one_div]
  have q0 : 0 ≤ qpr P d := (Real.exp_pos _).le
  calc
    _ ≤ 8 * (1/d^4) * (|C| * d^3) := by
      rw [mul_comm (8*qpr P d),mul_comm (8*(1/d^4))]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (mul_le_mul_of_nonneg_left u (by norm_num)) (by positivity) (by positivity)
    _ = 8*|C|/d := by field_simp
    _ ≤ η := (div_le_iff₀ d0).2 ((div_le_iff₀' hη).1 h)

theorem count_ev (hσ : 0 < σ) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ d : ℝ in atTop, (b₀:ℝ)/d * 2/d^(2+3*σ)*(C*d^3) ≤ η := by
  filter_upwards [eventually_gt_atTop 0,ev_power (show 2 < 2+3*σ by linarith) (b₀*2*C) hη] with d d0 h
  rw [Real.rpow_two] at h
  calc
    _ = (b₀*2*C)*d^2/d^(2+3*σ) := by field_simp
    _ ≤ η := (div_le_iff₀ (by positivity)).2 h

theorem gap_ev (hσ : 0 < σ) (hη : 0 < η) (C R : ℝ) :
    ∀ᶠ d : ℝ in atTop, ∀ T > 0, (b₀:ℝ)/d / (d^σ*T/d) * 2 * (C * d^(2*(σ/8)) * (R*T)) ≤ η := by
  filter_upwards [eventually_gt_atTop 0,ev_power (show 2*(σ/8) < σ by linarith) (b₀*2*C*R) hη]
    with d d0 h T t0
  calc
    _ = (b₀*2*C*R)*d^(2*(σ/8))/d^σ := by field_simp
    _ ≤ η := (div_le_iff₀ (by positivity)).2 h

theorem seven_ev (hσ : 0 < P.σ) (hη : 0 < η) (C : ℝ) (hR : 0 < R) :
    ∀ᶠ d : ℝ in atTop, ∀ T > 0, (b₀:ℝ)/d * K7 P d / (d^(-(9*P.σ))*T) *
      (C * d^(2*P.δ) * (R*T)) ≤ η := by
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have g := ev_power (show (1-14*P.σ)+P.σ/4+2*P.δ < 1 + -(9*P.σ) by unfold Params.δ; linarith)
    (b₀ * 18 * |C| * R) hη
  filter_upwards [eventually_gt_atTop 0,ev_levels hσ,g] with d d0 lev h T t0
  have n := lev P.B
  rw [dx,Real.rpow_neg d0.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at n
  rw [Real.rpow_add d0 _ (2*P.δ),Real.rpow_add d0 _ (P.σ/4),Real.rpow_add d0 1,Real.rpow_one] at h
  have k : 0 ≤ K7 P d := by unfold K7; positivity
  calc
    _ ≤ (b₀:ℝ)/d * K7 P d / (d^(-(9*P.σ))*T) * (|C| * d^(2*P.δ) * (R*T)) := by
      gcongr; exact le_abs_self _
    _ = (b₀ * 18 * |C| * R) * (d^(1-14*P.σ)*(lastLevel P.B d+1:ℝ)*d^(2*P.δ)) / (d*d^(-(9*P.σ))) := by
      unfold K7; field_simp
    _ ≤ η := (div_le_iff₀ (by positivity)).2 (le_trans (by gcongr) h)


def Rates (P : Params) (C R η d : ℝ) : Prop :=
  (P.B:ℝ) ≤ d ∧ Real.exp 1 ≤ threshold P d ∧
  (b₀:ℝ)/d * 2/d^(2+3*P.σ)*(C*d^3) ≤ η ∧
  8*qpr P d*(C*d^3) ≤ η ∧
  (∀ T > 0, (b₀:ℝ)/d / (d^P.σ*T/d) * 2 * (C * d^(2*P.δ) * (R*T)) ≤ η) ∧
  (∀ T > 0, (b₀:ℝ)/d * K7 P d / (d^(-(9*P.σ))*T) * (C * d^(2*P.δ) * (R*T)) ≤ η)

theorem rates_ev (hk : 0 < P.K) (hσ : 0 < P.σ) (hC : 0 < P.C₀)
    (C : ℝ) (hR : 0 < R) (hη : 0 < η) : ∀ᶠ d : ℝ in atTop, Rates P C R η d := by
  have c0 : 0 < min 1 (P.C₀/2) := by positivity
  have t := (tendsto_rpow_atTop (show 0 < 2*P.σ by positivity)).eventually_ge_atTop (Real.exp 1 / min 1 (P.C₀/2))
  filter_upwards [eventually_ge_atTop (P.B:ℝ), t,count_ev hσ hη C,aperture_ev hσ hk C hη,
    gap_ev hσ hη C R,seven_ev hσ hη C hR] with d a b c e f g
  exact ⟨a,(div_le_iff₀' c0).1 b,c,e,f,g⟩

theorem Rates.same {C : ℝ} (h : Rates P₀ C R η d) (s : SameFixed P₀ P) : Rates P C R η d := by
  unfold Rates threshold qpr K7 Params.δ at *
  rw [s.B,s.C₀,s.σ,s.K]
  exact h

theorem seam_goal (hk : 0 < P₀.K) : SeamGoal P₀ c := by
  intro R hR C η hη κ hκ
  by_cases hh : ∃ P, SameFixed P₀ P ∧ ExpOk P ∧ D1 P c
  · obtain ⟨P,s,e,p⟩ := hh
    have hσ : 0 < P₀.σ := s.σ ▸ e.σpos
    have hC : 0 < P₀.C₀ := s.C₀ ▸ p.C0pos
    obtain ⟨d,u⟩ := eventually_atTop.1 (rates_ev hk hσ hC C hR hη)
    refine ⟨d,fun P s e p m hm hd dm a ha _ Φ w o ms mo => ?_⟩
    obtain ⟨bl,thr,co,pl,gp,sv⟩ := (u _ dm).same s
    have b : (1024 : ℝ) ≤ P.B := by
      have z := p.cPb
      norm_num [b₀] at z
      linarith [p.BcP]
    have d0 : (0 : ℝ) < m := by exact_mod_cast hm
    have ht : 0 < a^2*(m:ℝ)^3 := by positivity
    exact ⟨count_est hd ms mo co,plane_est hd ms mo pl,gap_est hd ms ha mo (gp _ ht),
      seven_est hd ms ha mo thr b bl (sv _ ht),face_gap hm⟩
  · exact ⟨0,fun P s e p => False.elim (hh ⟨P,s,e,p⟩)⟩
end FH.DT
#print axioms FH.DT.seam_goal

