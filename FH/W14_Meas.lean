/-
FH.W14_Meas. Two inputs of the limit step of `V84K.ItemAV` (n = 2) and `V84K.Item1`:
* `A_meas`, `inc_meas`, `X_meas`  the current of `C86Q.path`, its increments and weighted increments are a.e. strongly measurable under
  the law, for every q; from `AllMeasT` (`Supply.meas`) and `D.Good` only, for times ≥ 0;
* `nE_int`  a * nE + b' is integrable under the law.
-/
import FH.C86Q_TPath
import FH.K8_Edge
open MeasureTheory Filter FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Meas
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT

section curr
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

theorem wch_ae (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) (ch : Fin 3) (e : Link d) (κ : ℕ) {s : ℝ} (h0 : 0 ≤ s) :
    AEStronglyMeasurable (fun γ : HB d J => wch P J c R₀ N q h₂ ch e κ s γ) (Interface.law b ε P hor d J c R₀ N) := by
  have ev (a : Ac d → ℝ) : Measurable fun γ : Ts d J => evs a κ 0 s γ.1.1 :=
    ((evs_meas a κ 0 s).comp measurable_subtype_coe).comp measurable_subtype_coe
  have w : Measurable fun γ : Ts d J => wch P J c R₀ N q h₂ ch e κ s γ.1 := (ev _).add (corr_measT q h₂ hD hs κ h0 ch e)
  refine (ind_meas P (f := fun γ : HB d J => wch P J c R₀ N q h₂ ch e κ s γ) w).aestronglyMeasurable.congr ?_
  exact (RQ.law_ae b ε P hor d J c R₀ N).mono fun γ hγ => Set.indicator_of_mem hγ _
theorem A_meas (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) (e : Link d) (κ : ℕ) {s : ℝ} (h0 : 0 ≤ s) :
    AEStronglyMeasurable (fun γ : HB d J => (𝐐).A e κ s γ) (Interface.law b ε P hor d J c R₀ N) := wch_ae q h₂ hD hs 0 e κ h0
/-- **(A)** -/
theorem inc_meas (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) (e : Link d) (κ : ℕ) {s t : ℝ} (h0 : 0 ≤ s) (h1 : 0 ≤ t) :
    AEStronglyMeasurable (fun γ : HB d J => (𝐐).inc (𝐐).A e κ s t γ) (Interface.law b ε P hor d J c R₀ N) :=
  (A_meas q h₂ hD hs e κ h1).sub (A_meas q h₂ hD hs e κ h0)
theorem X_meas (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) (w : Link d → ℝ) (κ : ℕ) {s t : ℝ} (h0 : 0 ≤ s) (h1 : 0 ≤ t) :
    AEStronglyMeasurable (fun γ : HB d J => (𝐐).X (𝐐).A w κ s t γ) (Interface.law b ε P hor d J c R₀ N) :=
  Finset.aestronglyMeasurable_fun_sum _ fun e _ => (inc_meas q h₂ hD hs e κ h0 h1).const_mul (w e)
end curr

section mean
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ}
  {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
theorem nE_meas : Measurable fun γ : HB d J => (FH.W13.Phys.nE γ.1 : ℝ) := by
  have h : Measurable fun ω : Hs d => (FH.W13.Phys.nE ω : ℝ) := PD.hs_meas fun c => (measurable_const : Measurable fun _ : Fin c.1 → ℝ => ((c.1 : ℕ) : ℝ))
  exact h.comp measurable_subtype_coe
/-- **(B)** -/
theorem nE_int (hT : V84KF.TameT b ε P hor d J c R₀ N r ρ τ) (hD : D.Good) (h₂ : 2 ≤ d) (hτ : 0 ≤ P.τ)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) (hP : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)) (a b' : ℝ) :
    Integrable (fun γ : HB d J => a * (FH.W13.Phys.nE γ.1 : ℝ) + b') (Interface.law b ε P hor d J c R₀ N) := by
  have h : Integrable (fun γ : HB d J => (FH.W13.Phys.nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N) :=
    (FH.K8.law_four hT hD h₂ hτ hZ 1 1).mono' nE_meas.aestronglyMeasurable (ae_of_all _ fun γ => by
      have n0 : (0:ℝ) ≤ FH.W13.Phys.nE γ.1 := Nat.cast_nonneg _
      have k : 1 + (FH.W13.Phys.nE γ.1 : ℝ) ≤ (1 + (FH.W13.Phys.nE γ.1 : ℝ))^4 := le_self_pow₀ (by linarith) (by norm_num)
      rw [Real.norm_eq_abs, abs_of_nonneg n0, one_mul, one_mul]
      linarith)
  exact (h.const_mul a).add (integrable_const b')
end mean
end FH.W14.Meas
#print axioms FH.W14.Meas.inc_meas
#print axioms FH.W14.Meas.X_meas
#print axioms FH.W14.Meas.nE_int
