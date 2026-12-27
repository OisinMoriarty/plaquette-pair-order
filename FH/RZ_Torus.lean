/-
FH.RZ_Torus: FH.TR9_Torus on the retained histories (state FH.RZ.St). Original text: **Theorem C.12(d) on the actual path model of the torus** (`torus`): from the state `St` of the stages, the majorant (C25) at `y` and the equality of the masses at the
fields `y + x h`, `|x| < θ/V`: positivity of `Z_d(y)`, the value (C22), and the first derivatives. No axioms, no `sorry`.
-/
import FH.RZ_Stage
import FH.RZ_RTransfer
open MeasureTheory FH.C FH.PA FH.HI
open FH.PB hiding stB prefTB prefB
open FHGR.U FHGR.U.W
open FH.R6 (pmC famC c5 mGB)
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.RZ
open FH.TR9 hiding St mass_real torus
open FH.RiskH.NP
open FH.CY.GT (expr)
section
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {k : ℕ} {U : Pot (pmC d J P hor)} {Fm : Fam (pmC d J P hor) g}
set_option maxHeartbeats 1600000 in
/-- the reference partition function at a real field is the mass -/
theorem mass_real (S : St b ε P d J hor g c R₀ k U Fm) {y : FHG.Fld} (hy : y.hor = hor) (n : ‖FH.W.cx y‖ ≤ c.del R₀ k) {Z : ℝ≥0∞}
    (h : ∫⁻ ω, ‖expr P hor y U ω ∅‖ₑ ∂muB P J g ∅ = Z) : FH.C.Zper (General.model g d J P hor) g (Part.pot (General.chosen g d J) U) (FH.W.cx y) = ((Z.toReal : ℝ) : ℂ) := by
  have cov := General.cover g d J P hor
  obtain ⟨⟨K, hE⟩, -⟩ := FH.PF.CN.abs_pre S.md S.hc S.h1 S.h2 S.pr S.ne S.m5 n
  have hs8 : |y.s| ≤ 1 / 8 := by
    have h : ‖FH.W.cx y 3‖ ≤ 1 / 8 := (norm_le_pi_norm _ 3).trans (n.trans ((FH.PF.CN.dl0 S.hc S.h1 k).trans S.hc.s.2.2))
    have e : FH.W.cx y 3 = ((y.s : ℝ) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h; exact h
  have hm : Measurable fun ω : General.chosen g d J => expr P hor y U ω.1 ∅ := FH.CY.GT.slice_meas hE
  have hZ : ∫⁻ ω : General.chosen g d J, ‖expr P hor y U ω.1 ∅‖ₑ ∂(General.model g d J P hor).mu g ∅ = Z :=
    (FH.RiskH.Part.lint_val cov.ms (cov.mu ∅) (fun ω => ‖expr P hor y U ω ∅‖ₑ)).trans h
  suffices he : ∀ ω : General.chosen g d J, expr P hor y U ω.1 ∅ = ((‖expr P hor y U ω.1 ∅‖ : ℝ) : ℂ) from FH.CY.GT.real_integral hm he hZ
  intro ω
  refine FH.CY.GT.real_expr (P := P) hy (by linarith) ?_
  have s := (FH.PF.CN.val_sum S.hc S.h1 S.pr.c17 S.pr.pot S.ne n ω ∅).of_norm
  have ey : (fun i => ((![y.b1, y.b2, y.v, y.s] i : ℝ) : ℂ) : C.Fld) = FH.W.cx y := by
    funext i; fin_cases i <;> rfl
  show (∑' a, (Part.pot (M:=pmC d J P hor) (General.chosen g d J) U).val a ω ∅ _).im = 0
  rw [Complex.im_tsum s, ← ey]
  simp only [(S.pr.pot _).2.2.2.2.1]
  exact tsum_zero
set_option maxHeartbeats 1600000 in
theorem torus (S : St b ε P d J hor g c R₀ k U Fm) (hD : D.Good) (hε : 0 < ε) (ed : Even d) (d4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    {y h : FHG.Fld} (hy : y.hor = hor) (hh : h.hor = y.hor) (n1 : ‖FH.W.cx h‖ ≤ 1) (n : ‖FH.W.cx y‖ ≤ c.del R₀ k / 2) (he : FH.PF.e2S c R₀ k ≤ 1) (ρ1 : tht P.τ / FHG.tvol d J ≤ c.del R₀ k / 4)
    {r₁ : ℝ} (hr : ∀ a i, (Fm.lab a).r i ≤ r₁) {Z : ℝ → ℝ≥0∞} (hT : FH.HY.Maj (pmC d J P hor) (Spn (famC (F0B b ε P hor d J c.κ g))) g (expr P hor y U) (Z 0) c.r₀ r₁ c.Ccl c.ccl)
    (hZ : ∀ x : ℝ, |x| < tht P.τ / FHG.tvol d J → ∫⁻ ω, ‖expr P hor (y.add h x) U ω ∅‖ₑ ∂muB P J g ∅ = Z x)
    {η : ℝ} (hη : η = Real.exp (Fintype.card (RC d J) * Real.exp (-(c.lam R₀ k * 2 ^ k))) - 1) (hη2 : η ≤ 1 / 2) :
    0 < FH.P.ZexP D ε P.μ P.ν d J y g ∧ Z 0 ≠ 0 ∧ Z 0 ≠ ⊤ ∧ |FH.P.ZexP D ε P.μ P.ν d J y g - (Z 0).toReal| ≤ η * (Z 0).toReal ∧
    |deriv (fun x => Real.log (FH.P.ZexP D ε P.μ P.ν d J (y.add h x) g) / FHG.tvol d J) 0 - deriv (fun x => Real.log (Z x).toReal / FHG.tvol d J) 0| ≤ 32 / tht P.τ * η ∧
    |deriv (fun x => Real.log (FH.P.ZexP D ε P.μ P.ν d J (y.add h x) g) / FHG.tvol d J) 0| ≤ 24 / tht P.τ := by
  have τ0 : 0 ≤ P.τ := hτ ▸ hD.τpos.le
  have gg : 0 ≤ D.g := by have t0 := hD.τpos; have as := FH.P.aStar_pos hD; unfold Local.g; positivity
  have tp := tht_pos τ0
  have tl := tht_le τ0
  have dl := (FH.PF.CN.dl0 S.hc S.h1 k).trans S.hc.s.2.2
  have V1 : (1:ℝ) ≤ FHG.tvol d J := by
    have a : (1:ℝ) ≤ d := by exact_mod_cast NeZero.one_le
    have b : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
    unfold FHG.tvol; nlinarith [one_le_pow₀ (n := 2) a]
  set V := FHG.tvol d J with hV
  set ρ := tht P.τ / V with hρ
  have V0 : 0 < V := by linarith
  have ρ0 : 0 < ρ := by positivity
  have ρ2 : ρ ≤ 1 / 92 := (div_le_self tp.le V1).trans tl
  have cd : ((Fintype.card (General.model g d J P hor).Cell : ℕ) : ℝ) = 4 * (d ^ 2 * J) := card_RC d J
  have cov := General.cover g d J P hor
  have C0 : 0 ≤ FH.HY.Cm P.τ := by unfold FH.HY.Cm; positivity
  have W0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
  have n9 : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖FH.W.cx y + z • FH.W.cx h‖ ≤ c.del R₀ k / 2 + ρ := fun z hz => by
    refine (norm_add_le _ _).trans (add_le_add n ?_)
    rw [norm_smul]; have : ‖z‖ < ρ := by simpa using hz
    exact (mul_le_of_le_one_right (norm_nonneg _) n1).trans this.le
  have nx : ∀ x : ℝ, |x| < ρ → ‖FH.W.cx (y.add h x)‖ ≤ c.del R₀ k := fun x hx => by
    rw [cx_add]; have := n9 (x:ℂ) (by simpa using hx); linarith
  have hz0 : ∫⁻ ω, ‖expr P hor y U ω ∅‖ₑ ∂muB P J g ∅ = Z 0 := by
    have := hZ 0 (by rw [abs_zero]; exact ρ0); rwa [add_zero'] at this
  have hs : ∀ x : ℝ, |x| < ρ → |(y.add h x).s| ≤ 1 / 2 := fun x hx => by
    have h' : ‖FH.W.cx (y.add h x) 3‖ ≤ 1 / 8 := (norm_le_pi_norm _ 3).trans ((nx x hx).trans dl)
    have e : FH.W.cx (y.add h x) 3 = (((y.add h x).s : ℝ) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h'; linarith
  have key := compare_line (M := General.model g d J P hor) S.md S.ok S.hc S.h1 S.h2 S.pr S.ne S.m5 (y₀ := FH.W.cx y) (e := FH.W.cx h) n n1 (Zb := Z 0) (r₁ := r₁) (A := FH.HY.Cm P.τ + 3) (ρ := ρ) (by linarith) hr
    (FH.RZ.GT.keep_major cov (FH.W.cx y) hT) ((FH.RiskH.Part.lint_val cov.ms (cov.mu ∅) (fun ω => ‖expr P hor y U ω ∅‖ₑ)).trans hz0) (K := fun ω => FH.HY.KK ω.1.1 / 2) (((FH.HY.KK_m.comp measurable_subtype_coe).div_const 2).comp measurable_subtype_coe) (fun y' hy' ω => ?_) (fun ω => by have := KK0 ω.1.1; positivity) (fun G => ?_) ?_ he ρ0 ρ1 ?_ (by linarith)
    (fun ω => w_line P hor ω.1.1 _ _) ?_ (f := fun x => FH.P.ZexP D ε P.μ P.ν d J (y.add h x) g) (Fr := fun x => (Z x).toReal) (fun x hx => ?_) (fun x hx => ?_) rfl hη hη2
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key
    simp only [add_zero'] at a1 a4
    refine ⟨a1, a2, a3, a4, ?_, ?_⟩
    · rw [deriv_div_const, deriv_div_const, ← sub_div, abs_div, abs_of_pos V0, div_le_iff₀ V0]
      refine a5.trans (le_of_eq ?_); rw [hρ]; field_simp
    · rw [deriv_div_const, abs_div, abs_of_pos V0, div_le_iff₀ V0]
      refine a6.trans (le_of_eq ?_); rw [hρ]; field_simp
  · have l1 : ‖FH.W.cx y‖ ≤ 1 / 8 := by linarith
    have l2 : ‖y'‖ ≤ 1 / 8 := by
      have := norm_add_le (FH.W.cx y) (y' - FH.W.cx y); rw [add_sub_cancel] at this; linarith
    refine (w_rat (J := J) P hν hor l1 l2 ω.1.1).trans (le_of_eq ?_)
    rw [cd]; unfold KV; congr 3; ring
  · refine (le_of_eq (FH.RiskH.Part.lint_val cov.ms (cov.mu G) (fun ω => ‖(pmC d J P hor).w (FH.W.cx y) ω‖ₑ * ENNReal.ofReal (Real.exp (FH.HY.KK ω.1 / 2))))).trans ((mom_up (J := J) τ0 hμ hν g0 g1 hor (y := FH.W.cx y) (by linarith) G).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    rw [cd]; nlinarith [mul_nonneg C0 W0]
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) ((mass_low (J := J) τ0 hμ hν g0 g1 hor (y := FH.W.cx y) (by linarith)).trans (le_of_eq (FH.RiskH.Part.lint_val cov.ms (cov.mu ∅) (fun ω => ‖(pmC d J P hor).w (FH.W.cx y) ω‖ₑ)).symm))
    rw [cd]; nlinarith [mul_nonneg C0 W0]
  · rw [cd, hρ]
    have e : (d:ℝ) ^ 2 * J = V := rfl
    rw [e]; unfold tht
    have : 0 < 20 * (FH.HY.Cm P.τ + 3) + 23 := by linarith
    refine le_of_eq ?_; field_simp
  · refine (Zrep_line (d := d) (J := J) b ε P hor hD.τpos gg τ0 hμ hν (κ := c.κ) (by linarith [S.hc.k, le_max_right c.Ccl 0]) g0 g1 ρ0 (fun z hz => (n9 z hz).trans (by linarith))).congr fun z hz => ?_
    exact S.tr _ ((n9 z hz).trans (by linarith))
  · rw [← cx_add, S.tr _ (nx x hx)]
    exact FH.PE.exact_allC b ε P hor d J hD hε ed d4 hτ g0 (show (y.add h x).hor = hor from hy) (hs x hx)
  · rw [← cx_add]
    exact mass_real S (show (y.add h x).hor = hor from hy) (nx x hx) (hZ x hx)
end
#print axioms torus
end FH.RZ
