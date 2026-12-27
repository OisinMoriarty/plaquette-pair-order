/-
K8_ErMean. The errors of the replacement of the density times in (H19) vanish in the mean: along m → ∞ with J ∣ m,
∫ ‖∑ a, Er1 + ∑ a, Er2‖ → 0. Dominated convergence: `osc` at almost every history; the majorant is a constant.
The bound of the density primitive is `V84KB.rr_const`. HYPOTHESIS to be supplied by the owner of C3: `hms`, the measurability of
the error at fixed m.
-/
import FH.K9_Size
import FH.V84K_Bare
open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K8
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.K9
open FH.V84K (LDom Tz)
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E}
  {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ}

variable (b ε P hor J c R₀ N ρ τ f o l) in
/-- the total error -/
def ErS [Fintype (Lab' b ε P hor d J c R₀ N)] (m : ℕ) (γ : HB d J) : ℂ :=
  ∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ + ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ

theorem ErS_le [Fintype (Lab' b ε P hor d J c R₀ N)] (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) {γ : HB d J} (hγ : γ ∈ Tz d J) {m : ℕ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h1 : ∀ r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ‖ ≤ C) (h2 : ∀ r s (k : Fin (m^2)) e, ‖K9.Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ C)
    (h3 : ∀ r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ - K9.Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ δ) :
    ‖ErS b ε P hor J c R₀ N ρ τ f o l m γ‖ ≤
      ((∑ a : Lab' b ε P hor d J c R₀ N, F a.1) * (Fintype.card (Link d) * (2 * C) + (∑ e, ∑ x, |f e x|) * 2)) * δ := by
  unfold ErS
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => Er1_le (l := l) hF h8 hp hγ a hC hδ h1 h2 h3))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => Er2_le (l := l) hF h8 hp hγ a hδ h3))).trans (le_of_eq ?_))
  rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem er_mean [Fintype (Lab' b ε P hor d J c R₀ N)] (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good)
    (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N)
    (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    (hP : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N))
    (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8)
    (hms : ∀ m : ℕ, 0 < m → J ∣ m → AEStronglyMeasurable (ErS b ε P hor J c R₀ N ρ τ f o l m) (Interface.law b ε P hor d J c R₀ N)) :
    (∀ m : ℕ, 0 < m → J ∣ m → Integrable (ErS b ε P hor J c R₀ N ρ τ f o l m) (Interface.law b ε P hor d J c R₀ N)) ∧
    Tendsto (fun m : ℕ => ∫ γ, ‖ErS b ε P hor J c R₀ N ρ τ f o l m γ‖ ∂Interface.law b ε P hor d J c R₀ N) (atTop ⊓ 𝓟 {m | J ∣ m}) (𝓝 0) := by
  have hT := RQ.law_ae b ε P hor d J c R₀ N
  obtain ⟨H, H0, hH⟩ := FH.V84KB.rr_const (P := P) (c := c) (R₀ := R₀) (N := N) hF h8 hD h₂ hp f o
  let C' := H + ∑ e, |o e|
  have C0 : 0 ≤ C' := by positivity
  have vb (γ) (hγ : γ ∈ Tz d J) (e : Link d) (u : ℝ) : ‖Vt b ε P hor J c R₀ N (f e) u γ - o e‖ ≤ C' := by
    have po : |o e| ≤ ∑ e, |o e| := Finset.single_le_sum (f := fun e => |o e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
    by_cases hu : 0 ≤ u ∧ u ≤ J
    · rw [Vt_in _ hu]
      exact (hH u hu e γ hγ).trans (le_add_of_nonneg_right ((abs_nonneg _).trans po))
    · unfold Vt
      rw [dif_neg hu, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact po.trans (le_add_of_nonneg_left H0)
  let S := (∑ a : Lab' b ε P hor d J c R₀ N, F a.1) * (Fintype.card (Link d) * (2 * C') + (∑ e, ∑ x, |f e x|) * 2)
  have S0 : 0 ≤ S := mul_nonneg (Finset.sum_nonneg fun a _ => hF _) (by positivity)
  have dom (m : ℕ) (γ) (hγ : γ ∈ Tz d J) : ‖ErS b ε P hor J c R₀ N ρ τ f o l m γ‖ ≤ S * (2 * C') :=
    ErS_le (l := l) hF h8 hp hγ C0 (by positivity) (fun _ _ _ _ => vb γ hγ _ _) (fun _ _ _ _ => vb γ hγ _ _) fun _ _ _ _ =>
      (norm_sub_le _ _).trans ((add_le_add (vb γ hγ _ _) (vb γ hγ _ _)).trans (le_of_eq (two_mul _).symm))
  refine ⟨fun m m0 hd => (integrable_const (S * (2 * C'))).mono' (hms m m0 hd) (hT.mono fun γ hγ => dom m γ hγ), ?_⟩
  have good : ∀ᶠ m : ℕ in atTop ⊓ 𝓟 {m | J ∣ m}, 0 < m ∧ J ∣ m :=
    eventually_inf_principal.2 ((eventually_gt_atTop 0).mono fun m h0 hd => ⟨h0,hd⟩)
  have := tendsto_integral_filter_of_dominated_convergence (μ := Interface.law b ε P hor d J c R₀ N) (l := atTop ⊓ 𝓟 {m : ℕ | J ∣ m})
    (F := fun m γ => ‖ErS b ε P hor J c R₀ N ρ τ f o l m γ‖) (f := fun _ => 0) (fun _ => S * (2 * C'))
    (good.mono fun m hm' => (hms m hm'.1 hm'.2).norm)
    (Eventually.of_forall fun m => hT.mono fun γ hγ => by rw [norm_norm]; exact dom m γ hγ) (integrable_const _) ?_
  · simpa using this
  filter_upwards [goods_ae h₂ hD h hm, closed_ae (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (c := c) (R₀ := R₀) (N := N)] with γ hγ hc
  rw [Metric.tendsto_nhds]
  intro η η0
  let δ := η / (S + 1)
  have d0 : 0 < δ := by positivity
  have os := eventually_all.2 fun e : Link d => osc q h₂ hD h hm hloc h9 hν hδ hC hγ hc (f e) d0
  refine eventually_inf_principal.2 ?_
  filter_upwards [os, eventually_gt_atTop 0] with m hm' m0 hd
  have := ErS_le (l := l) (o := o) hF h8 hp hγ.1 (m := m) C0 d0.le (fun _ _ _ _ => vb γ hγ.1 _ _) (fun _ _ _ _ => vb γ hγ.1 _ _) fun r s k e => by
    unfold Ww K9.Wc
    rw [sub_sub_sub_cancel_right, kc_val m0 hd]
    exact hm' e hd _ (by split_ifs <;> norm_num) s k k.isLt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine this.trans_lt ?_
  change S * (η / (S+1)) < η
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith
end FH.K8
#print axioms FH.K8.er_mean
