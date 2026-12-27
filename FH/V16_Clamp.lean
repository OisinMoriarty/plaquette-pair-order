/- Keep the pointwise derivative in HX_WH.trunc. Its interval factors let us
   vary an interior test before clipping, without a Sobolev contact-set theorem. -/
import FH.HX_WI
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem clipped (hℓ : Hm ℓ N) (hσ : σ = 1 ∨ σ = -1) {φ : V → ℝ} (hφ : Smooth φ) {e : ℝ} (he : 0 < e) (h1' : ∀ x ∈ bdry, σ * φ x ≤ -e) (h2 : lam ≠ ⊤ → ∀ x ∈ bdry, -2 * lam.toReal + e ≤ σ * φ x) :
    ∃ ψ, Strict σ lam ψ ∧ ℓ ψ = ℓ φ ∧ (∀ x, ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ grad ψ x = τ • grad φ x) := by
  obtain ⟨a, hab, ha, ha2⟩ : ∃ a, a < -(e / 2) ∧ (∀ x ∈ bdry, a < σ * φ x) ∧ (lam ≠ ⊤ → -2 * lam.toReal + e / 4 ≤ a - e / 4) := by
    by_cases hl : lam = ⊤
    · obtain ⟨M, hM⟩ := bdry_cpt.exists_bound_of_continuousOn (f := fun x => σ * φ x) (continuous_const.mul hφ.continuous).continuousOn
      have hM0 := (norm_nonneg _).trans (hM 0 zero_bdry)
      exact ⟨-(M + e), by linarith, fun x hx => by have := (abs_le.1 (hM x hx)).1; linarith, fun h => absurd hl h⟩
    · have := h1' 0 zero_bdry; have := h2 hl 0 zero_bdry
      exact ⟨-2 * lam.toReal + e / 2, by linarith, fun x hx => by linarith [h2 hl x hx], fun _ => by linarith⟩
  obtain ⟨T, T1, T2, T3, T4⟩ := clamp hab (show 0 < e / 4 by linarith)
  have ss := s2 hσ
  let ψ : V → ℝ := fun x => σ * T (σ * φ x)
  have sψ : Smooth ψ := contDiff_const.mul (T1.comp (contDiff_const.mul hφ))
  have hψ : ∀ x, σ * ψ x = T (σ * φ x) := fun x => by show σ * (σ * _) = _; rw [← mul_assoc, ss, one_mul]
  have gψ : ∀ x, ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ grad ψ x = τ • grad φ x := fun x => by
    obtain ⟨τ, h, t0, t1⟩ := T2 (σ * φ x)
    refine ⟨τ, t0, t1, ?_⟩
    have g := (h.comp_hasFDerivAt x (((hφ.differentiable (by simp)) x).hasFDerivAt.const_mul σ)).const_mul σ
    funext i; unfold grad; rw [show ψ = fun x => σ * (T ∘ fun x => σ * φ x) x from rfl, g.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.smul_apply]
    rw [show σ * (τ * (σ * (fderiv ℝ φ x) (Pi.single i 1))) = (σ * σ) * (τ * (fderiv ℝ φ x) (Pi.single i 1)) by ring, ss, one_mul]
  refine ⟨ψ, ⟨sψ, e / 4, by linarith, fun x _ => ?_⟩, ?_, gψ⟩
  · rw [hψ]; have := T4 (σ * φ x); exact ⟨by linarith, fun hl => by have := ha2 hl; linarith⟩
  · have wφ := sob_smW φ hφ; have wψ := sob_smW ψ sψ
    set O : Set V := {x | σ * φ x ∈ Set.Ioo a (-(e / 2))} with hO
    have oO : IsOpen O := isOpen_Ioo.preimage (continuous_const.mul hφ.continuous)
    have sχ : Smooth fun x => φ x - ψ x := hφ.sub sψ
    have t := near_test sχ oO (fun x hx => ⟨ha x hx, by linarith [h1' x hx]⟩) (fun x hx => by
      have : T (σ * φ x) = σ * φ x := T3 _ ⟨hx.1.le, hx.2.le⟩
      show φ x - σ * T (σ * φ x) = 0
      rw [this, ← mul_assoc, ss, one_mul, sub_self])
    have := hℓ.eqQ (wφ.sub wψ) (sob_smW _ t.1) fun x hx => (Set.indicator_of_mem hx (fun x => φ x - ψ x)).symm
    rw [hℓ.sub' wφ wψ, hℓ.tr _ t] at this; linarith

#print axioms clipped
end FHE.V16
