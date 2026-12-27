/-
FH.HX_TZP: **Lemma G.1 for the definite model** `modelP D pref` (`G_1_modelP`), in the encoded form `FHG.G_1`. The proof compares ground energies (locality of the
dressed generator, rare failures, tiling) and uses the entropy bound `0 ≤ p_β - p_∞ ≤ log 256/β`; the cluster expansion of the text is not used.
-/
import FH.HX_TZO

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

section G
variable {D : Local} (hD : D.Good)
lemma fl_sum (μ u : ℝ) (S : Type) [Fintype S] [DecidableEq S] : (∑ x : S, HI.emb x (fl μ u) : Matrix (S → Loc) (S → Loc) ℂ) = ((-μ:ℝ):ℂ) • QS S + ((-u:ℝ):ℂ) • spS S := by
  have e : spS S = ∑ x : S, HI.emb x sd := by
    have h := fl_dg (S := S) 0 (-1)
    have h1 : fl 0 (-1) = sd := by rw [fl_eq]; simp
    rw [h1] at h; rw [h]; unfold spS; congr 1; funext s; congr 1; ring
  have q : QS S = ∑ x : S, HI.emb x qd := rfl
  rw [e, q, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [fl_eq, emb_add, emb_smul, emb_smul]
lemma tilt0 (s : FHG.Shape) : tiltB s FHG.Fld.zero = z0 := by
  funext e; unfold tiltB; split_ifs <;> rfl
/-- the layer is the generator of the graph -/
lemma cx_K (ε : ℝ) (s : FHG.Shape) (μ u g : ℝ) : cx ((layP D ε s).K μ u g) = gK D (ord s) (bfs (s := s)) bsn ε μ u g := by
  have e : (layP D ε s).K μ u g = rpt (FH.P.HP D ε s FHG.Fld.zero) - μ • rpt (QS s.V) - u • rpt (spS s.V) - g • ∑ x : s.V, (rpt (D.bF x) + (rpt (D.bF x))ᵀ) := rfl
  have b : ∀ x : s.V, cx (rpt (D.bF x)) = D.bF x := fun x => cx_rpt (bF_RM D x)
  rw [e, cx_sub, cx_sub, cx_sub, cx_smul, cx_smul, cx_smul, cx_sum]
  simp only [cx_add, cx_T, b]
  rw [cx_rpt (by unfold FH.P.HP; exact gH_RM ε), cx_rpt QS_RM, cx_rpt (by unfold spS; exact RM.dg _)]
  unfold gK FH.P.HP pins; rw [tilt0, fl_sum]; push_cast; rw [neg_smul, neg_smul]; simp only [sub_eq_add_neg, add_assoc]
lemma K_sym (ε : ℝ) (s : FHG.Shape) (μ u g : ℝ) : ((layP D ε s).K μ u g)ᵀ = (layP D ε s).K μ u g := by
  apply cx_inj; rw [cx_T, cx_K]; exact gK_h D _ _ _ ε μ u g
lemma pr0_E (ε : ℝ) (s : FHG.Shape) (μ u g : ℝ) : (layP D ε s).pr0 μ u g = -(Esh D ε μ u g s / s.N) := by
  haveI : Nonempty (layP D ε s).ι := ⟨(fun _ _ => false : s.V → Loc)⟩
  unfold FHG.Layer.pr0; rw [minE_gs (K_sym ε s μ u g), cx_K, neg_div]; rfl
def lgL : ℝ := Real.log (Fintype.card Loc)
lemma lgL_nn : 0 ≤ lgL := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Loc))
/-- the entropy bound -/
lemma pr_pr0 (ε : ℝ) (s : FHG.Shape) (hs : 0 < s.N) (μ u g : ℝ) {β : ℝ} (hβ : 1 ≤ β) : |(layP D ε s).pr β μ u g - (layP D ε s).pr0 μ u g| ≤ lgL * β⁻¹ := by
  haveI : Nonempty (layP D ε s).ι := ⟨(fun _ _ => false : s.V → Loc)⟩
  have b0 : 0 < β := by linarith
  have hK := K_sym (D := D) ε s μ u g
  obtain ⟨h1, h2⟩ := pf_bd (herm_cx hK) b0
  have c : Real.log (Fintype.card (layP D ε s).ι) = s.N * lgL := by
    have : Fintype.card (layP D ε s).ι = Fintype.card Loc ^ (s.a * s.b) := by
      have : Fintype.card (s.V → Loc) = Fintype.card Loc ^ (s.a * s.b) := by rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rw [← this]; exact Fintype.card_congr (Equiv.refl _)
    rw [this]; push_cast; rw [Real.log_pow]; unfold lgL FHG.Shape.N; push_cast; ring
  unfold FHG.Layer.pr FHG.Layer.pr0; rw [trE_pf hK, minE_gs hK]; rw [c] at h2
  set l := Real.log (pf β (cx ((layP D ε s).K μ u g)))
  set G := gs (cx ((layP D ε s).K μ u g))
  have e : l / (β * s.N) - -G / s.N = (l + β * G) / (β * s.N) := by field_simp; ring
  have p : 0 < β * s.N := mul_pos b0 hs
  rw [e, abs_of_nonneg (div_nonneg (by linarith) p.le), div_le_iff₀ p]
  have : lgL * β⁻¹ * (β * s.N) = s.N * lgL := by field_simp
  rw [this]; linarith
lemma N_pos {s : FHG.Shape} (h : s.Ok) : 0 < s.N := by
  have : 1 ≤ s.a ∧ 1 ≤ s.b := by unfold FHG.Shape.Ok at h; split_ifs at h <;> omega
  have a : (1:ℝ) ≤ s.a := by exact_mod_cast this.1
  have b : (1:ℝ) ≤ s.b := by exact_mod_cast this.2
  unfold FHG.Shape.N; positivity
lemma tor_ok {L : ℕ} (e : Even L) (h : 4 ≤ L) : (FHG.tor L).Ok := by unfold FHG.Shape.Ok FHG.tor; exact ⟨e, e, h, h⟩
include hD in
/-- **Lemma G.1 for the definite model** -/
theorem G_1_modelP (pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot) : FHG.G_1 (modelP D pref) := by
  have s1 := σ1n (D := D); have s2 := σ2n (D := D); have c0 := cE_nn hD; have l0 := lgL_nn; have g0 := g_ps hD
  set q : ℝ := 2048 * σ2 D + 128 * σ1 D + 1 with hq
  have q1 : 1 ≤ q := by rw [hq]; nlinarith
  have qp : 0 < q := by linarith
  refine ⟨q⁻¹, inv_pos.mpr qp, 4 * cE D + lgL + 1, by positivity, fun ε e0 e1 => ?_⟩
  have eq : ε * q ≤ 1 := by have := mul_le_mul_of_nonneg_right e1 qp.le; rwa [inv_mul_cancel₀ qp.ne'] at this
  have el : ε ≤ 1 := e1.trans (inv_le_one_of_one_le₀ q1)
  have n1 := mul_nonneg s1 e0.le; have n2 := mul_nonneg s2 e0.le
  have eq' : 2048 * (σ2 D * ε) + 128 * (σ1 D * ε) + ε ≤ 1 := by rw [hq] at eq; linarith
  have sml : Sml D ε := ⟨e0.le, el, by
    have : σ2 D * ε^2 ≤ σ2 D * ε := by have := mul_le_mul_of_nonneg_left el n2; nlinarith
    push_cast; linarith, by push_cast; linarith⟩
  have two : ∀ μ u g, |μ| ≤ 1 → 0 ≤ g → g ≤ 1 → |u| ≤ D.g / (64 * ε^2) → ∀ s s' : FHG.Shape, s.Ok → s'.Ok →
      |(layP D ε s).pr0 μ u g - (layP D ε s').pr0 μ u g| ≤ 2 * cE D * (s.inv + s'.inv) := fun μ u g hμ h0 h1 hu s s' h h' => by
    rw [pr0_E, pr0_E]; have := E_pair hD ⟨sml, e0, hμ, h0, h1, hu⟩ h h'
    rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  have iv : ∀ s : FHG.Shape, 0 ≤ s.inv := fun s => by unfold FHG.Shape.inv; positivity
  refine ⟨fun μ u g hμ h0 h1 hu s s' h h' β β' hβ hβ' => ?_, fun μ hμ L eL hL β hβ => ?_⟩
  · show |(layP D ε s).pr β μ u g - (layP D ε s').pr β' μ u g| ≤ _
    have a := two μ u g hμ h0 h1 hu s s' h h'
    have b := pr_pr0 (D := D) ε s (N_pos h) μ u g hβ; have b' := pr_pr0 (D := D) ε s' (N_pos h') μ u g hβ'
    have i1 := iv s; have i2 := iv s'
    have j1 : 0 ≤ β⁻¹ := by positivity
    have j2 : 0 ≤ β'⁻¹ := by positivity
    have : |(layP D ε s).pr β μ u g - (layP D ε s').pr β' μ u g| ≤ 2 * cE D * (s.inv + s'.inv) + lgL * β⁻¹ + lgL * β'⁻¹ := by
      rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2, b'.1, b'.2]
    refine this.trans ?_
    have k1 := mul_nonneg c0 (add_nonneg i1 i2); have k2 := mul_nonneg c0 (add_nonneg j1 j2); have k3 := mul_nonneg l0 (add_nonneg i1 i2)
    nlinarith
  · have u0 : |(0:ℝ)| ≤ D.g / (64 * ε^2) := by rw [abs_zero]; positivity
    set f : ℕ → ℝ := fun k => (layP D ε (FHG.tor (2 * k))).pr0 μ 0 0 with hf
    have ti : ∀ k : ℕ, (FHG.tor (2 * k)).inv = (k:ℝ)⁻¹ := fun k => by
      unfold FHG.Shape.inv FHG.tor; push_cast; rw [mul_inv]; ring
    have ok : ∀ k : ℕ, 2 ≤ k → (FHG.tor (2 * k)).Ok := fun k h => tor_ok (even_two_mul k) (by omega)
    have cau : CauchySeq f := by
      rw [Metric.cauchySeq_iff']; intro δ hδ
      obtain ⟨n, hn⟩ := exists_nat_gt (4 * cE D / δ)
      refine ⟨n + 2, fun k hk => ?_⟩
      have a := two μ 0 0 hμ le_rfl zero_le_one u0 _ _ (ok k (by omega)) (ok (n+2) (by omega))
      rw [ti, ti] at a
      rw [Real.dist_eq]; refine a.trans_lt ?_
      have m0 : (0:ℝ) < ((n+2:ℕ):ℝ) := by positivity
      have m1 : (k:ℝ)⁻¹ ≤ ((n+2:ℕ):ℝ)⁻¹ := inv_anti₀ m0 (by exact_mod_cast hk)
      have m2 : 4 * cE D * ((n+2:ℕ):ℝ)⁻¹ < δ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ m0]; rw [div_lt_iff₀ hδ] at hn
        have : (n:ℝ) ≤ ((n+2:ℕ):ℝ) := by push_cast; linarith
        nlinarith
      have := mul_le_mul_of_nonneg_left m1 c0; linarith
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete cau
    have e : FHG.pinf (modelP D pref) ε μ = p := hp.limUnder_eq
    have T : Tendsto f atTop (𝓝 (FHG.pinf (modelP D pref) ε μ)) := by rw [e]; exact hp
    refine ⟨T, ?_⟩
    show |(layP D ε (FHG.tor L)).pr β μ 0 0 - _| ≤ _
    have b := pr_pr0 (D := D) ε (FHG.tor L) (N_pos (tor_ok eL hL)) μ 0 0 hβ
    have w : |(layP D ε (FHG.tor L)).pr0 μ 0 0 - FHG.pinf (modelP D pref) ε μ| ≤ 2 * cE D * (2 * (L:ℝ)⁻¹ + 0) := by
      refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub T).abs) (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))).const_mul _) ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      have := two μ 0 0 hμ le_rfl zero_le_one u0 _ _ (tor_ok eL hL) (ok k hk)
      rw [ti, show (FHG.tor L).inv = 2 * (L:ℝ)⁻¹ by unfold FHG.Shape.inv FHG.tor; ring] at this; exact this
    have i1 : 0 ≤ (L:ℝ)⁻¹ := by positivity
    have j1 : 0 ≤ β⁻¹ := by positivity
    have : |(layP D ε (FHG.tor L)).pr β μ 0 0 - FHG.pinf (modelP D pref) ε μ| ≤ 4 * cE D * (L:ℝ)⁻¹ + lgL * β⁻¹ := by
      rw [abs_le] at *; constructor <;> linarith [b.1, b.2, w.1, w.2]
    refine this.trans ?_
    have k2 := mul_nonneg c0 j1; have k3 := mul_nonneg l0 i1
    nlinarith
end G
end FH.HX.Pm
#print axioms FH.HX.Pm.G_1_modelP
