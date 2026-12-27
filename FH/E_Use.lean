/-
FH.E_Use: parts of E.15, E.16 derived, and the uses of Part E in Parts D and F as applications.
-/
import FH.E_Stmt3
import FH.E_Elem
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## E.15: what follows from the definition (E18) alone -/
theorem Cl_top (q ℓ σ) : Cl q ℓ σ ⊤ = ⨅ (J : V → V) (ν : SM) (_ : Feas ℓ J ν ∧ ν.sgn σ), cost q J := by unfold Cl; rw [if_pos rfl]
theorem Cl_fin (q ℓ σ) {lam : ℝ≥0∞} (h : lam ≠ ⊤) :
    Cl q ℓ σ lam = ⨅ (J : V → V) (ν : SM) (_ : Feas ℓ J ν), cost q J + lam * er (ν.tv - |ℓ one|) := by unfold Cl; rw [if_neg h]
/-- monotone in `λ < ∞` -/
theorem Cl_mono (q ℓ σ) {lam lam' : ℝ≥0∞} (h : lam ≤ lam') (h' : lam' ≠ ⊤) : Cl q ℓ σ lam ≤ Cl q ℓ σ lam' := by
  rw [Cl_fin _ _ _ h', Cl_fin _ _ _ (ne_top_of_le_ne_top h' h)]
  refine iInf_mono fun J => iInf_mono fun ν => iInf_mono fun _ => ?_
  gcongr
/-- `𝒞₀ ≤ 𝒞_λ` for all `λ ≤ ∞` -/
theorem Cl_zero_le (q ℓ σ) (lam : ℝ≥0∞) : Cl q ℓ σ 0 ≤ Cl q ℓ σ lam := by
  by_cases h : lam = ⊤
  · rw [h, Cl_top, Cl_fin _ _ _ ENNReal.zero_ne_top]
    refine iInf_mono fun J => iInf_mono fun ν => le_iInf fun hf => iInf_le_of_le hf.1 ?_
    simp
  · exact Cl_mono _ _ _ (zero_le _) h
def SM.zero : SM := ⟨0, 0, inferInstance, inferInstance, by simp, by simp, Measure.MutuallySingular.zero_left⟩
theorem SM.zero_int (f : V → ℝ) : SM.zero.int f = 0 := by simp [SM.zero, SM.int]
theorem smooth_one : Smooth one := contDiff_const
theorem grad_one : grad one = fun _ => 0 := by funext x i; simp [grad, show one = fun _ => (1:ℝ) from rfl]
theorem ip_grad_one (J : V → V) : ip Q J (grad one) = 0 := by rw [grad_one]; simp [ip, dot]
/-- `ν(∂Q) = m` for a feasible pair -/
theorem Feas.mass {ℓ J ν} (h : Feas ℓ J ν) : (ν.p Set.univ).toReal - (ν.n Set.univ).toReal = ℓ one := by
  have h1 := h.2 one smooth_one
  rw [ip_grad_one, zero_add] at h1
  rw [← h1]; simp [SM.int, one, Measure.real]
/-- E.15(5), first step: at `m = 0` a reaction of one sign vanishes, so the feasible currents are the fields with normal data `ℓ` -/
theorem Feas.normal {ℓ J ν σ} (h : Feas ℓ J ν) (hs : ν.sgn σ) (hσ : σ = 1 ∨ σ = -1) (h0 : ℓ one = 0) : Normal J ℓ := by
  have hm := h.mass
  rw [h0] at hm
  have := ν.fp; have := ν.fn
  have hz : ν.p = 0 ∧ ν.n = 0 := by
    rcases hσ with hσ | hσ
    · have h1 := hs.1 hσ
      rw [h1] at hm
      simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero] at hm
      exact ⟨Measure.measure_univ_eq_zero.1 ((ENNReal.toReal_eq_zero_iff _).1 hm |>.resolve_right (measure_ne_top _ _)), h1⟩
    · have h1 := hs.2 hσ
      rw [h1] at hm
      simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, zero_sub, neg_eq_zero] at hm
      exact ⟨h1, Measure.measure_univ_eq_zero.1 ((ENNReal.toReal_eq_zero_iff _).1 hm |>.resolve_right (measure_ne_top _ _))⟩
  refine ⟨h.1, fun f hf => ?_⟩
  rw [← h.2 f hf]; simp [SM.int, hz.1, hz.2]
/-- a field with normal data `ℓ` is a competitor for `𝒞_∞(ℓ)` -/
theorem Cl_top_le {q ℓ σ U} (h : Normal U ℓ) : Cl q ℓ σ ⊤ ≤ cost q U := by
  rw [Cl_top]
  refine iInf_le_of_le U (iInf_le_of_le SM.zero (iInf_le_of_le ⟨⟨h.1, fun f hf => ?_⟩, ?_⟩ le_rfl))
  · rw [SM.zero_int, add_zero]; exact h.2 f hf
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
/-- **E.15(5) follows from E.15(2).** -/
theorem E_15_5_of_2 (h2 : E_15_2) : E_15_5 := by
  intro q cq Cq ℓ N σ hd h0
  obtain ⟨J, ν, hf, hs, hc⟩ := h2 q cq Cq ℓ N σ hd ⊤ ENNReal.top_ne_zero
  have hn := hf.normal (hs rfl) hd.2.2.1 h0
  have hc' : cost q J = Cl q ℓ σ ⊤ := by rw [← hc]; simp [pc]
  exact ⟨J, hn, hc', fun U' hU => hc'.trans_le (Cl_top_le hU)⟩

/-! ## Restriction to a sub-cube -/
theorem meas_Qs (s : ℝ) (x : V) : MeasurableSet (Qs s x) := by
  unfold Qs; simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
theorem meas_Q : MeasurableSet Q := by
  unfold Q; simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
theorem grad_off {f : V → ℝ} {x : V} (h : x ∉ tsupport f) : grad f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
  funext i; simp [grad, h1.fderiv_eq]
theorem Test.mono {U U' : Set V} {f} (h : Test U f) (hU : U ⊆ U') : Test U' f := ⟨h.1, h.2.1, h.2.2.trans hU⟩
theorem L2v.mono {U U' : Set V} {J} (h : L2v U' J) (hU : U ⊆ U') : L2v U J := ⟨h.1, (lintegral_mono_set hU).trans_lt h.2⟩
theorem setInt_eq {U U' : Set V} (hm : MeasurableSet U') (hU : U ⊆ U') {g : V → ℝ} (hg : ∀ x ∉ U, g x = 0) : ∫ x in U', g x = ∫ x in U, g x :=
  setIntegral_eq_of_subset_of_forall_diff_eq_zero hm hU fun x hx => hg x hx.2
theorem DivFree.mono {U U' : Set V} {J} (h : DivFree U' J) (hm : MeasurableSet U') (hU : U ⊆ U') : DivFree U J := by
  intro η hη
  rw [← h η (hη.mono hU)]
  exact (setInt_eq hm hU fun x hx => by rw [grad_off fun hx' => hx (hη.2.2 hx'), dot_zero]).symm
theorem W12.mono {U U' : Set V} {u p} (h : W12 U' u p) (hm : MeasurableSet U') (hU : U ⊆ U') : W12 U u p := by
  refine ⟨⟨h.fn.1, (lintegral_mono_set hU).trans_lt h.fn.2⟩, h.gr.mono hU, fun η hη i => ?_⟩
  have h1 := h.weak η (hη.mono hU) i
  rw [setInt_eq hm hU fun x hx => by rw [grad_off fun hx' => hx (hη.2.2 hx')]; simp,
    setInt_eq hm hU fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hη.2.2 hx'), mul_zero]] at h1
  exact h1
theorem sq_meas {J : V → V} (h : Measurable J) : Measurable fun x => sq (J x) := by unfold sq; fun_prop
theorem en_mono {U U' : Set V} {J} (h : L2v U' J) (hU : U ⊆ U') : en U J ≤ en U' J := by
  refine setIntegral_mono_set ⟨(sq_meas h.1).aestronglyMeasurable, ?_⟩ (Eventually.of_forall fun _ => sq_nn _) hU.eventuallyLE
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nn _)]; exact h.2

/-- **E.16(4) from (1), (2), (3) and Theorem E.9** (line 1720), all hypotheses of E.9 discharged. -/
theorem E_16_item4 {q cq Cq ℓ N σ Cg e lam J ω} (hg : Gain Cg e ω) (hCg : 0 < Cg) (hE : E1 q cq Cq) (hω : Cq / cq = ω) (hJ : L2v Q J)
    (hen : en Q J ≤ Cq / cq * CP ^ 2 * N ^ 2) (hdual : ∃ ψ p, DualMax q ℓ σ lam ψ p)
    (h2 : ∀ ψ p, DualMax q ℓ σ lam ψ p → ∀ᵐ x ∂volume.restrict Q, Sub q (p x) (J x)) (h3 : DivFree Q J) :
    ∀ x₀ ρ s, Qs ρ x₀ ⊆ Q → 0 < s → s ≤ ρ → en (Qs s x₀) J ≤ Cg * (s / ρ) ^ (2 + e) * (Cq / cq) * CP ^ 2 * N ^ 2 := by
  intro x₀ ρ s hQ hs hsρ
  obtain ⟨ψ, p, hψ⟩ := hdual
  have hW : W12 Q ψ p := by rcases hψ with h | h <;> exact h.1
  have hρ : 0 < ρ := hs.trans_le hsρ
  have h4 := hg q cq Cq hE hω x₀ ρ hρ ψ p J (hW.mono meas_Q hQ) (hJ.mono hQ) (h3.mono meas_Q hQ)
    (ae_mono (Measure.restrict_mono hQ le_rfl) (h2 ψ p hψ)) s hs hsρ
  refine h4.trans ?_
  have h5 : 0 ≤ Cg * (s / ρ) ^ (2 + e) := mul_nonneg hCg.le (Real.rpow_nonneg (by positivity) _)
  have := mul_le_mul_of_nonneg_left ((en_mono hJ hQ).trans hen) h5
  linarith

/-! ## Uses in Part D -/
/-- the functional `ℓ - ρ dA` -/
def subT (ℓ : (V → ℝ) → ℝ) {j : ℕ} (r : Dy j → ℝ) : (V → ℝ) → ℝ := fun f => ℓ f - tcInt r f
/-- **Use of E.15(7) and (5) in Theorem D.19** (lines 3490, 3494, 3496): the pair `(J, ϱ dA)` exists; `J` is divergence free with weak normal
`ℓ - ϱ dA`, whose total is `0`; and `∫q*(J) ≥ 𝒞_∞(ℓ-ϱ)`, so D.17 applies to the adjusted record. -/
theorem use_D19 (h7 : E_15_7) {q cq Cq ℓ N σ} (hd : Dat q cq Cq ℓ N σ) {lam : ℝ≥0∞} (hl : lam ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : V → V) (j : ℕ) (r : Dy j → ℝ), Normal J (subT ℓ r) ∧ subT ℓ r one = 0 ∧ (lam = ⊤ → ∀ P, 0 ≤ σ * r P) ∧
      Cl q (subT ℓ r) σ ⊤ + (if lam = ⊤ then 0 else lam * er (tcL1 r - |ℓ one|)) ≤ Cl q ℓ σ lam + er ε := by
  obtain ⟨J, j, r, hf, hm, hs, hc⟩ := (h7 q cq Cq ℓ N σ hd ε hε).1 lam hl
  have hn : Normal J (subT ℓ r) := ⟨hf.1, fun f hff => by rw [subT, ← hf.2 f hff]; ring⟩
  refine ⟨J, j, r, hn, by rw [subT, hm, sub_self], hs, le_trans ?_ hc⟩
  unfold pc
  exact add_le_add (Cl_top_le hn) le_rfl

/-! ## Uses in Part F -/
/-- **Use of E.13 and E.15(1) in Lemma F.1 and Part J** (lines 3579, 3963): for limits of admitted records (`A = 1`) the obstacle cost has a bound
that depends on `α` and `c_q` only: not on `λ`, `C_q`, or the sequence. -/
theorem use_F1 (h13 : E_13) (h1 : E_15_1) {α : ℝ} (h0 : 0 < α) (hα : α < 1) {cq : ℝ} : ∃ K : ℝ, ∀ (a : ℕ → ℝ) (jD : ℕ → ℕ) (w : ℕ → FaceMeas),
    (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto jD atTop atTop → (∀ n, E15a α (a n) 1 (jD n) (w n).fl) →
    Tendsto (fun n => ((2 : ℝ) ^ jD n)⁻¹ * (w n).tv) atTop (𝓝 0) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (l : Flux) (ℓ : (V → ℝ) → ℝ), (∀ j P, Tendsto (fun n => (w (s n)).fl j P) atTop (𝓝 (l j P))) ∧ Rep l ℓ ∧
      ∀ q Cq σ, E1 q cq Cq → SgnOk σ (ℓ one) → ∀ lam, Cl q ℓ σ lam ≤ er K := by
  obtain ⟨_, _, h⟩ := h13
  obtain ⟨Cα, hCα, h⟩ := h α h0 hα
  refine ⟨CP ^ 2 * (Cα * Real.sqrt 1) ^ 2 / (4 * cq), fun a jD w h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨_, s, hs, l, ℓ, h7, _, _, _, h8, h9, _⟩ := h 1 a jD w h2 h3 h4 h5 h6
  exact ⟨s, hs, l, ℓ, h7, h8, fun q Cq σ hq hσ lam => (h1 q cq Cq ℓ _ σ ⟨hq, h9, hσ⟩).1 lam⟩
/-- **Use of E.16 and E.10 in Theorem F.22, Steps 3 and 5** (lines 3903, 3907), for one value `J` of the limiting current: for `K` large, chosen before
`λ`, `ℓ` (only `‖ℓ‖ ≤ N` counts), the number of levels and the trial ratio `ϱ₀ ≤ 2/K`, the mean of the limiting trace sum is at most `ε`
(`1/64` in the text). `ρ₀ = d/2`, `x₀` at depth `d`. The hypothesis `lam ≠ 0` holds in Ranges III and IV. -/
theorem use_F22 (h10 : E_10) (h4 : E_15_4) {ω Cg e α γ d c₁ c₂ N ε : ℝ} (hω : 1 ≤ ω) (hCg : 0 < Cg) (he : 0 < e) (hG : Gain Cg e ω) (h0 : 0 < α) (hα : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hγ : (1 - e) / 2 < γ) (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε) :
    ∃ K₀ > 0, ∀ K ≥ K₀, ∀ q cq Cq ℓ σ, Dat q cq Cq ℓ N σ → Cq / cq = ω → ∀ lam, lam ≠ 0 → ∀ J, L2v Q J → Concl16 q cq Cq ℓ N σ Cg e lam J →
      ∀ x₀, Qs (d / 2) x₀ ⊆ Q → ∀ θ, 0 < θ → θ ≤ 2 / K → ∀ μ, RCube μ x₀ θ c₁ c₂ → ∀ J₀, ∫⁻ y, er (lhsE13 α γ J θ J₀ y) ∂μ ≤ er ε := by
  obtain ⟨K₁, hK₁, h1⟩ := E10_choice (Eb := ω * CP ^ 2 * N ^ 2) hCg hα hγ hc₁ hc₂ (half_pos hd) ε hε
  refine ⟨max K₁ (4 * c₁ / d), lt_max_of_lt_left hK₁, fun K hK q cq Cq ℓ σ hdat hr lam hl J hJ hcon x₀ hx θ hθ hθK μ hμ J₀ => ?_⟩
  obtain ⟨ψ, p, hψ⟩ := (h4 q cq Cq ℓ N σ hdat lam hl).1
  have hW : W12 Q ψ p := by rcases hψ with h | h <;> exact h.1
  have hK0 : 0 < K := hK₁.trans_le ((le_max_left _ _).trans hK)
  have hc : c₁ * θ ≤ d / 2 := by
    have h2 : 4 * c₁ / d ≤ K := (le_max_right _ _).trans hK
    rw [div_le_iff₀ hd] at h2
    rw [le_div_iff₀ hK0] at hθK
    have h3 : c₁ * θ * K ≤ d / 2 * K := by nlinarith
    exact le_of_mul_le_mul_right h3 hK0
  refine (h10 ω Cg e hω hCg he hG α γ h0 hα hγ0 hγ1 q cq Cq hdat.1 hr x₀ (d / 2) (half_pos hd) hx ψ p J (hW.mono meas_Q hx) (hJ.mono hx)
    (hcon.2.2.1.mono meas_Q hx) (ae_mono (Measure.restrict_mono hx le_rfl) (hcon.2.1 hl ψ p hψ)) θ c₁ c₂ hθ hc₁ hc₂ hc μ hμ J₀).trans ?_
  refine ENNReal.ofReal_le_ofReal (h1 K ((le_max_left _ _).trans hK) θ hθ hθK _ (integral_nonneg fun _ => sq_nn _) ?_)
  have := (en_mono hJ hx).trans hcon.1.2
  rwa [hr] at this

#print axioms Cl_mono
#print axioms Cl_zero_le
#print axioms E_15_5_of_2
#print axioms E_16_item4
#print axioms use_D19
#print axioms use_F1
#print axioms use_F22
end FHE
