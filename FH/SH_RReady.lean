/-
  Choose polynomially narrow slots once at the root scale. Their
  inverse logarithms, including the depth of the tree, are bounded
  by the allowed power of the root side.
-/
import FH.SH_RInd
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Filter Topology
variable {s Csep ζ : ℝ} {P₀ : Params} {S : State}

def slotWidth (Csep s : ℝ) := A.width (max Csep 0 + 2) s

structure Ready (Pal : Palette) (P : Params) (Csep s : ℝ) : Prop where
  s1 : 1 ≤ s
  sB : (P.B:ℝ)^2 ≤ s
  slot : A.start Pal P.B 1 ≤ s
  lg : R7.Lg P.τ (4 * P.σ) s
  log : 1 + Real.log s ≤ s^P.σ
  sep : max Csep 0 + 7 ≤ s^P.σ

theorem ready_ev (Pal : Palette) (P : Params) (Csep : ℝ) (hσ : 0 < P.σ) :
    ∃ s₀, ∀ s, s₀ ≤ s → Ready Pal P Csep s := by
  obtain ⟨s₁,hl⟩ := R7.lg_ev P.τ (show 0 < 4 * P.σ by positivity)
  have h1 := tendsto_rpow_atTop hσ
  have h2 : ∀ᶠ s : ℝ in atTop, Real.log s ≤ 1 / 2 * s ^ P.σ := by
    have := (isLittleO_log_rpow_atTop hσ).def (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [this,eventually_ge_atTop 1] with s hs h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
        abs_of_nonneg (by positivity)] at hs
    exact hs
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((P.B:ℝ)^2),
    eventually_ge_atTop (A.start Pal P.B 1),eventually_ge_atTop s₁,h2,
    h1.eventually_ge_atTop (max Csep 0 + 7)] with s hs hb ha hl' hlog he
  exact ⟨hs,hb,ha,hl s hl',by linarith only [he,hlog,le_max_right Csep 0],he⟩

theorem ready_uniform (Pal : Palette) (P₀ : Params) (c : DConst) (Csep : ℝ) :
    ∃ s₀, ∀ (S : State), MOk P₀ c S → ∀ s, s₀ ≤ s → Ready Pal S.P Csep s := by
  by_cases hp : 0 < P₀.σ
  · obtain ⟨s₀,hh⟩ := ready_ev Pal P₀ Csep hp
    refine ⟨s₀,fun S hS s hs => ?_⟩
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hh s hs
    rw [← hS.same.B] at h2 h3
    rw [← hS.same.σ] at h4 h5 h6
    rw [← hS.same.τ] at h4
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  refine ⟨0,fun S hS _ _ => ?_⟩
  exact (hp (by rw [← hS.same.σ]; exact hS.exp.σpos)).elim

namespace Ready
variable (R : Ready Pal P Csep s)
include R

theorem pos : 0 < s := zero_lt_one.trans_le R.s1
theorem big (he : ExpOk P) (hz : ζ = P.ζ ∨ ζ = 1 - 14 * P.σ) : (P.B:ℝ) ≤ s^ζ := by
  have hh : (1 / 2 : ℝ) ≤ ζ := by
    rcases hz with rfl|rfl <;> linarith [he.s3,he.σpos,he.s4,he.θγ,he.γhalf]
  exact (Real.le_sqrt_of_sq_le R.sB).trans (by rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le R.s1 hh)

theorem clock_width (hσ : 0 < P.σ) :
    qAp P s ≤ slotWidth Csep s ∧ slotWidth Csep s ≤ s^(-Csep) ∧
      A.timeFactor (slotWidth Csep s) * (1 + Real.log s) ≤ s^(4 * P.σ) := by
  have hs := R.s1
  have hs0 := R.pos
  have h0 := Real.log_nonneg hs
  have hm : 0 ≤ max Csep 0 := le_max_right _ _
  have h1 := R.log
  have h2 := R.sep
  have ht := A.log_width (show 0 ≤ max Csep 0 + 2 by positivity) hs
  have hh : A.timeFactor (slotWidth Csep s) ≤ s^(2 * P.σ) := by
    refine ht.trans ?_
    rw [show 2 * P.σ = P.σ + P.σ by ring,Real.rpow_add hs0]
    exact mul_le_mul (by linarith only [h2]) h1 (by positivity) (by positivity)
  refine ⟨?_,Real.rpow_le_rpow_of_exponent_le hs (by linarith [le_max_left Csep 0]),?_⟩
  · have hp : 0 < slotWidth Csep s := A.width_pos _ hs0
    rw [qAp,← Real.exp_log hp,Real.exp_le_exp]
    have he := Real.rpow_le_rpow_of_exponent_le hs (show 2 * P.σ ≤ 4 * P.σ by linarith)
    unfold A.timeFactor at hh
    linarith only [hh,he,neg_le_abs (Real.log (slotWidth Csep s))]
  · have he := h1.trans (Real.rpow_le_rpow_of_exponent_le hs (show P.σ ≤ 2 * P.σ by linarith))
    rw [show 4 * P.σ = 2 * P.σ + 2 * P.σ by ring,Real.rpow_add hs0]
    exact mul_le_mul hh he (by positivity) (by positivity)

end Ready
#print axioms ready_uniform
#print axioms Ready.clock_width
end FH.QG.SH.R
