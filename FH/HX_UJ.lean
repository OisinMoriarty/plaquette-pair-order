/-
FH.HX_UJ: **Theorem G.5 for the definite model** (`G_5_modelP`). Small sides: the pure model at an arbitrarily large side (`core_small`); large sides: (H48), (Z1) at the anchor (`core_large`).
-/
import FH.HX_UI
import FH.G_Cite1

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P
open FHG (Fix3 Par Thr HC tor)

variable {D : Local} (hD : D.Good) (pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot)
local notation "MD" => modelP D pref
local notation "pI" => FHG.pinf (modelP D pref)

/-- entropy bound at every temperature -/
lemma pr_pr0' (ε : ℝ) (s : FHG.Shape) (hs : 0 < s.N) (μ u g : ℝ) {β : ℝ} (b0 : 0 < β) : |(layP D ε s).pr β μ u g - (layP D ε s).pr0 μ u g| ≤ lgL * β⁻¹ := by
  haveI : Nonempty (layP D ε s).ι := ⟨(fun _ _ => false : s.V → Loc)⟩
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

include hD in
/-- Lemma G.1 at temperature zero and at every temperature -/
lemma G1z : ∃ eG > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ eG → ∀ μ, |μ| ≤ 1 → ∀ L : ℕ, Even L → 4 ≤ L →
    |(layP D ε (tor L)).pr0 μ 0 0 - pI ε μ| ≤ C * (L:ℝ)⁻¹ ∧ ∀ β, 0 < β → |(layP D ε (tor L)).pr β μ 0 0 - pI ε μ| ≤ C * ((L:ℝ)⁻¹ + β⁻¹) := by
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G_1_modelP hD pref
  have l0 := lgL_nn
  refine ⟨eG, heG, lgL + 2 * CG, by positivity, fun ε e0 e1 μ hμ L ev hL => ?_⟩
  have L4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have a := ((hG ε e0 e1).2 μ hμ L ev hL L (by linarith)).2
  have N0 := N_pos (tor_ok ev hL)
  have b := pr_pr0' (D := D) ε (tor L) N0 μ 0 0 (show (0:ℝ) < L by linarith)
  have p0 : |(layP D ε (tor L)).pr0 μ 0 0 - pI ε μ| ≤ (lgL + 2 * CG) * (L:ℝ)⁻¹ := by
    have a' : |(layP D ε (tor L)).pr L μ 0 0 - pI ε μ| ≤ _ := a
    rw [abs_le] at *; constructor <;> linarith [a'.1, a'.2, b.1, b.2]
  refine ⟨p0, fun β hβ => ?_⟩
  have c := pr_pr0' (D := D) ε (tor L) N0 μ 0 0 hβ
  have : 0 ≤ CG * β⁻¹ := by positivity
  rw [abs_le] at *; constructor <;> linarith [p0.1, p0.2, c.1, c.2]

set_option maxHeartbeats 1000000 in
include hD in
/-- **small sides**: `p_∞` is quadratic around every small slope, up to `Cε` -/
theorem core_small : ∃ V > 0, V ≤ 1/4 ∧ ∃ c > 0, ∃ C > 0, ∃ e1 > 0, ∀ ε, 0 < ε → ε ≤ e1 → ∀ μ, |μ| ≤ V → ∃ k : ℝ, ∀ v, |v| ≤ V →
    c * v^2 - C * ε ≤ pI ε (μ + v) - pI ε μ - k * v ∧ pI ε (μ + v) - pI ε μ - k * v ≤ C * v^2 + C * ε := by
  obtain ⟨μ1, m1, m2, c, hc, C, hC, LX, H⟩ := eX_two hD
  obtain ⟨C3, e3, hC3, he3, -, h3⟩ := H_3_proof hD
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G1z hD pref
  refine ⟨min μ1 (1/4), by positivity, min_le_right _ _, c, hc, C + 2 * (C3 + CG), by positivity, min (min e3 eG) 1, by positivity, fun ε e0 e1 μ hμ => ?_⟩
  have ε3 : ε ≤ e3 := e1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have εG : ε ≤ eG := e1.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨n0, hn0⟩ := exists_nat_ge (1/ε)
  obtain ⟨L, hL, ev⟩ : ∃ L, L = 2 * (LX + n0 + 2) ∧ Even L := ⟨_, rfl, even_two_mul _⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n+1 := ⟨L-1, by omega⟩
  have L4 : 4 ≤ n+1 := by omega
  have Lr : (4:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast L4
  have Le : 1/ε ≤ ((n+1:ℕ):ℝ) := hn0.trans (by exact_mod_cast (by omega : n0 ≤ n+1))
  have Li : ((n+1:ℕ):ℝ)⁻¹ ≤ ε := by rw [inv_le_comm₀ (by linarith) e0, ← one_div]; exact Le
  have hN := Nn_pos (L := n+1)
  have NL : ((n+1:ℕ):ℝ) ≤ Nn (n+1) := by unfold Nn; nlinarith
  have Ni : (Nn (n+1))⁻¹ ≤ ε := (inv_anti₀ (by linarith) NL).trans Li
  obtain ⟨k, hk⟩ := H (n+1) inferInstance ev (by omega) μ (hμ.trans (min_le_left _ _))
  have conn : ∀ μ', |μ'| ≤ 1 → |pI ε μ' - -(eX (n+1) μ' * (Nn (n+1))⁻¹)| ≤ (C3 + CG) * ε := fun μ' h => by
    have a := (hG ε e0 εG μ' h (n+1) ev L4).1
    have b := (h3 ε e0 ε3 (n+1) inferInstance ev L4 μ' h).2.1
    rw [pr0_tor ε μ' 0 n L4, Complex.ofReal_zero, zero_smul, sub_zero] at a
    have b' : |(gs (Hmu D (n+1) ε μ') - eX (n+1) μ') * (Nn (n+1))⁻¹| ≤ C3 * ε := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
      calc _ ≤ C3 * ε * Nn (n+1) * (Nn (n+1))⁻¹ := mul_le_mul_of_nonneg_right b (inv_pos.mpr hN).le
        _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]
    have c := mul_le_mul_of_nonneg_left Li hCG.le
    rw [div_eq_mul_inv] at a; rw [sub_mul] at b'
    rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b'.1, b'.2]
  have hμ4 : |μ| ≤ 1/4 := hμ.trans (min_le_right _ _)
  refine ⟨k * (Nn (n+1))⁻¹, fun v hv => ?_⟩
  obtain ⟨l1, l2⟩ := hk v (hv.trans (min_le_left _ _))
  have a := conn μ (by linarith); have b := conn (μ + v) ((abs_add_le _ _).trans (by have := hv.trans (min_le_right _ _); linarith))
  have i0 := (inv_pos.mpr hN).le
  have l1' := mul_le_mul_of_nonneg_right l1 i0; have l2' := mul_le_mul_of_nonneg_right l2 i0
  have e1 : (c * v^2 * Nn (n+1) - C) * (Nn (n+1))⁻¹ = c * v^2 - C * (Nn (n+1))⁻¹ := by field_simp
  have e2 : (C * v^2 * Nn (n+1) + C) * (Nn (n+1))⁻¹ = C * v^2 + C * (Nn (n+1))⁻¹ := by field_simp
  have e3 : (-eX (n+1) (μ + v) + eX (n+1) μ - k * v) * (Nn (n+1))⁻¹ = -(eX (n+1) (μ + v) * (Nn (n+1))⁻¹) + eX (n+1) μ * (Nn (n+1))⁻¹ - k * (Nn (n+1))⁻¹ * v := by ring
  rw [e1, e3] at l1'; rw [e2, e3] at l2'
  have c1 := mul_le_mul_of_nonneg_left Ni hC.le
  obtain ⟨a1, a2⟩ := abs_le.mp a; obtain ⟨b1, b2⟩ := abs_le.mp b
  have sq : 0 ≤ 2 * (C3 + CG) * v^2 := by positivity
  constructor <;> nlinarith

/-- what is proved at one field: the slope stays in `[-1,1]`, the two-sided bound for `p_∞`, and the up-count version of Lemma G.1 -/
def CoreAt (D : Local) (pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot) (c C δ ε μ m v : ℝ) : Prop := |μ + v| ≤ 1 ∧ |v| ≤ 1 ∧
  c * v^2 - C * δ ≤ FHG.pinf (modelP D pref) ε (μ + v) - FHG.pinf (modelP D pref) ε μ - m * v ∧
  FHG.pinf (modelP D pref) ε (μ + v) - FHG.pinf (modelP D pref) ε μ - m * v ≤ C * v^2 + C * δ ∧
  ∀ ℓ : ℕ, Even ℓ → 4 ≤ ℓ → ∀ T, 1 ≤ T → |(layP D ε (tor ℓ)).pr T (μ + v) (v/2) 0 - FHG.pinf (modelP D pref) ε (μ + v)| ≤ C * (δ + (ℓ:ℝ)⁻¹ + T⁻¹)

set_option maxHeartbeats 1000000 in
include hD in
theorem coreS : ∃ V > 0, V ≤ 1/4 ∧ ∃ c > 0, ∃ C > 0, ∃ e1 > 0, ∀ ε, 0 < ε → ε ≤ e1 → ∀ μ m, |μ| ≤ V → FHG.IsSub MD ε μ m → ∀ v, |v| ≤ V → CoreAt D pref c C ε ε μ m v := by
  obtain ⟨V, hV, V4, c, hc, C, hC, e1, he1, H⟩ := core_small hD pref
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G1z hD pref
  have s1 := σ1n (D := D); have s2 := σ2n (D := D); have g0 := g_ps hD; have r0 := cR_nn hD; have l0 := lgL_nn
  set C' := (C + C)^2 / (2*c) with hC'
  have C'0 : 0 ≤ C' := by positivity
  set q : ℝ := 2048 * Pm.σ2 D + 128 * Pm.σ1 D + 1 with hq
  have q1 : 1 ≤ q := by rw [hq]; nlinarith
  refine ⟨V, hV, V4, c/2, by positivity, 2 * C + c/2 + C' + 4 * cR D + 2 * lgL + CG, by positivity, min (min (min e1 eG) (min 1 q⁻¹)) (min (V^2) (D.g/64)), by positivity, fun ε e0 he μ m hμ hs v hv => ?_⟩
  have ε1 : ε ≤ e1 := he.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have εG : ε ≤ eG := he.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have εo : ε ≤ 1 := he.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have εq : ε ≤ q⁻¹ := he.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have εV : ε ≤ V^2 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have εg : ε ≤ D.g/64 := he.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k, hk⟩ := H ε e0 ε1 μ hμ
  set ω := Real.sqrt ε with hω
  have ω0 : 0 < ω := Real.sqrt_pos.mpr e0
  have ω2 : ω^2 = ε := Real.sq_sqrt e0.le
  have ωV : ω ≤ V := by rw [hω]; exact Real.sqrt_le_iff.mpr ⟨hV.le, εV⟩
  have b1 : ∀ x, |x| ≤ V → |μ + x| ≤ 1 := fun x hx => (abs_add_le _ _).trans (by linarith)
  have sub : ∀ x, |x| ≤ V → m * x ≤ pI ε (μ + x) - pI ε μ := fun x hx => by have := hs (μ + x) (b1 x hx); rw [add_sub_cancel_left] at this; linarith
  have w1 : |ω| ≤ V := by rw [abs_of_pos ω0]; exact ωV
  have w2 : |(-ω)| ≤ V := by rw [abs_neg]; exact w1
  have hk' : ∀ x, |x| ≤ V → c * x^2 - C * ω^2 ≤ pI ε (μ + x) - pI ε μ - k * x ∧ pI ε (μ + x) - pI ε μ - k * x ≤ C * x^2 + C * ω^2 := by rw [ω2]; exact hk
  obtain ⟨u1, u2⟩ := sub_core (f := fun x => pI ε (μ + x) - pI ε μ) hc hC.le hC.le ω0 (sub _ w1) (sub _ w2) (hk' _ w1).2 (by have := (hk' _ w2).2; rwa [neg_sq] at this) (hk' v hv).1 (hk' v hv).2
  rw [ω2, ← hC'] at u1 u2
  have p1 : 0 ≤ (C + c/2 + 4 * cR D + 2 * lgL + CG) * ε := by positivity
  have p2 : 0 ≤ (C + C' + 4 * cR D + 2 * lgL + CG) * v^2 := by positivity
  have v1 : |v| ≤ 1 := by linarith
  refine ⟨b1 v hv, v1, by linarith, by linarith, fun ℓ hev hl T hT => ?_⟩
  have eq : ε * q ≤ 1 := by have := mul_le_mul_of_nonneg_right εq (by linarith : (0:ℝ) ≤ q); rwa [inv_mul_cancel₀ (by linarith)] at this
  have n1 := mul_nonneg s1 e0.le; have n2 := mul_nonneg s2 e0.le
  have eq' : 2048 * (Pm.σ2 D * ε) + 128 * (Pm.σ1 D * ε) + ε ≤ 1 := by rw [hq] at eq; linarith
  have sml : Sml D ε := ⟨e0.le, εo, by
    have : Pm.σ2 D * ε^2 ≤ Pm.σ2 D * ε := by have := mul_le_mul_of_nonneg_left εo n2; nlinarith
    push_cast; linarith, by push_cast; linarith⟩
  have hu : |v/2| ≤ 1/2 := by rw [abs_div, abs_two]; linarith
  have R : Rng D ε (μ+v) (v/2) 0 := ⟨sml, e0, b1 v hv, le_rfl, zero_le_one, by
    rw [le_div_iff₀ (by positivity)]
    have : ε^2 ≤ ε := by nlinarith
    nlinarith [abs_nonneg (v/2)]⟩
  have a := up_small hD R (tor_ok hev hl)
  have b := pr_pr0' (D := D) ε (tor ℓ) (N_pos (tor_ok hev hl)) (μ+v) (v/2) 0 (show 0 < T by linarith)
  have d := (hG ε e0 εG (μ+v) (b1 v hv) ℓ hev hl).1
  have a' : 4 * |v/2| * (cR D * ε^2) ≤ 4 * cR D * ε := by
    have e2 : cR D * ε^2 ≤ cR D * ε := mul_le_mul_of_nonneg_left (by nlinarith) r0
    have : |v/2| * (cR D * ε^2) ≤ 1 * (cR D * ε) := mul_le_mul (by linarith) e2 (by positivity) zero_le_one
    linarith
  have i1 : 0 ≤ (ℓ:ℝ)⁻¹ := by positivity
  have i2 : 0 ≤ T⁻¹ := by positivity
  have t1 : 0 ≤ (2 * C + c/2 + C' + 2 * lgL + CG) * ε := by positivity
  have t2 : 0 ≤ (2 * C + c/2 + C' + 4 * cR D + 2 * lgL) * (ℓ:ℝ)⁻¹ := by positivity
  have t3 : 0 ≤ (2 * C + c/2 + C' + 4 * cR D + lgL + CG) * T⁻¹ := by positivity
  rw [abs_le] at *; constructor <;> nlinarith [a.1, a.2, b.1, b.2, d.1, d.2]

set_option maxHeartbeats 6000000 in
include hD in
/-- **large sides** -/
theorem coreL (h : HC) : ∃ c > 0, ∃ C > 0, ∃ e1 > 0, ∀ F : Fix3, F.Ok → ∀ t : Thr, 2 ≤ t.Df0 → t.em ≤ e1 → ∀ Cy > 0, ∃ d0 : ℝ, ∀ q : Par, q.Ok F t → ∀ μ m (d R : ℕ), d0 ≤ d → q.ε₀ ^ (-F.A) ≤ d →
    F.θ * d / 2 ≤ R → (R:ℝ) ≤ F.θ * d → FHG.InI MD F q d μ → FHG.IsSub MD q.ε μ m → ∀ β, FHG.Anchor MD F d R β → FHG.PartH MD F q h R β →
      ∀ v, |v| ≤ Cy * (d:ℝ) ^ (-F.γ) → CoreAt D pref c C (R:ℝ)⁻¹ q.ε μ m v := by
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G_1_modelP hD pref
  have g0 := g_ps hD
  have hM := modelP_Ok hD pref
  obtain ⟨hc, hC, hv0, hmo⟩ := h.pos
  set K := 4 * CG + h.C with hK
  have K0 : 0 < K := by positivity
  set C' := (h.C + K)^2 / (2*h.c) with hC'
  have C'0 : 0 ≤ C' := by positivity
  refine ⟨h.c/2, by positivity, h.C + h.c/2 + K + C' + 6 * CG + 3, by positivity, min (min eG 1) (D.g/384), by positivity, fun F hF t ht hem Cy hCy => ?_⟩
  obtain ⟨d1, hd1⟩ := FHG.window hF hM (Cy + 1) (by positivity)
  obtain ⟨t0, t1⟩ := hF.θ
  have evt : ∀ᶠ d : ℝ in atTop, d ^ (-F.γ) < min h.v0 (1/2) / Cy := (tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (by positivity))
  obtain ⟨d2, hd2⟩ := eventually_atTop.1 evt
  refine ⟨max (max d1 d2) (max 1 (2 * (4 + 1/h.v0^2) / F.θ)), fun q hq μ m d R hd hA hR1 hR2 hμ hs β an ph v hv => ?_⟩
  have dd1 : d1 ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have dd2 := hd2 d ((le_max_right _ _).trans ((le_max_left _ _).trans hd))
  have dd3 : (1:ℝ) ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have dd4 : 2 * (4 + 1/h.v0^2) / F.θ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have dp : (0:ℝ) < d := by linarith
  have e0 := hq.e.1
  have em : q.ε ≤ min (min eG 1) (D.g/384) := hq.e.2.2.2.trans hem
  have εG : q.ε ≤ eG := em.trans ((min_le_left _ _).trans (min_le_left _ _))
  have εo : q.ε ≤ 1 := em.trans ((min_le_left _ _).trans (min_le_right _ _))
  have εg : q.ε ≤ D.g/384 := em.trans (min_le_right _ _)
  have R0 : 4 + 1/h.v0^2 ≤ R := by rw [div_le_iff₀ t0] at dd4; linarith
  have iv : 0 < 1/h.v0^2 := by positivity
  have R4 : (4:ℝ) ≤ R := by linarith
  have Rp : (0:ℝ) < R := by linarith
  have R4n : 4 ≤ R := by exact_mod_cast R4
  have hdg : 0 ≤ (d:ℝ) ^ (-F.γ) := by positivity
  have hRg : 0 ≤ (R:ℝ) ^ (-(1/2):ℝ) := by positivity
  set ω := (R:ℝ) ^ (-(1/2):ℝ) with hω
  have ω0 : 0 < ω := by positivity
  have ω2 : ω^2 = (R:ℝ)⁻¹ := by rw [hω, ← Real.rpow_natCast, ← Real.rpow_mul Rp.le]; norm_num; exact Real.rpow_neg_one _
  have ωv : ω ≤ h.v0 := by
    have : ω^2 ≤ h.v0^2 := by
      rw [ω2, inv_le_comm₀ Rp (by positivity), ← one_div]; linarith
    exact (pow_le_pow_iff_left₀ ω0.le hv0.le two_ne_zero).mp this
  have win : ∀ w, |w| ≤ Cy * (d:ℝ)^(-F.γ) ∨ |w| ≤ ω → FHG.InI MD F q R (μ + w) := fun w hw => by
    refine hd1 q hq.e0.1 d R dd1 hA hR1 hR2 μ w hμ ?_
    have p1 : 0 ≤ Cy * (d:ℝ)^(-F.γ) := by positivity
    have p2 : 0 ≤ Cy * ω := by positivity
    rcases hw with h | h <;> nlinarith
  have I0 : FHG.InI MD F q R μ := by have := win 0 (Or.inr (by rw [abs_zero]; exact ω0.le)); rwa [add_zero] at this
  have one : ∀ x, FHG.InI MD F q R x → |x| ≤ 1 := fun x hx => mu_le hM hF (by show 2 * (1:ℝ) ≤ _; linarith) hq (by linarith) hx
  have vm : |v| ≤ min h.v0 (1/2) := by
    refine hv.trans ((mul_le_mul_of_nonneg_left dd2.le hCy.le).trans (le_of_eq ?_)); field_simp
  have vv0 := vm.trans (min_le_left _ _); have v2 := vm.trans (min_le_right _ _)
  have Rβ : (R:ℝ) ≤ β := by have := an.β1.1; nlinarith
  have β1 : 1 ≤ β := by linarith
  have βi : β⁻¹ ≤ (R:ℝ)⁻¹ := inv_anti₀ Rp Rβ
  have Ri : 0 ≤ (R:ℝ)⁻¹ := by positivity
  have conn : ∀ x, |x| ≤ 1 → |(layP D q.ε (tor R)).pr β x 0 0 - pI q.ε x| ≤ 2 * CG * (R:ℝ)⁻¹ := fun x hx => by
    refine (((hG q.ε e0 εG).2 x hx R an.ev R4n β β1).2).trans ?_
    have := mul_le_mul_of_nonneg_left βi hCG.le; linarith
  obtain ⟨n, rfl⟩ : ∃ n, R = n+1 := ⟨R-1, by omega⟩
  have eN : (tor (n+1)).N = ((n+1:ℕ):ℝ)^2 := by unfold FHG.Shape.N FHG.tor; push_cast; ring
  have CN : h.C / (tor (n+1)).N ≤ h.C * ((n+1:ℕ):ℝ)⁻¹ := by
    rw [eN, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ Rp (by nlinarith)) hC.le
  set k := deriv (fun x => (layP D q.ε (tor (n+1))).pr β x 0 0) μ with hk
  have h48 : ∀ x, FHG.InI MD F q (n+1:ℕ) (μ + x) → |x| ≤ h.v0 → h.c * x^2 - K * ω^2 ≤ pI q.ε (μ + x) - pI q.ε μ - k * x ∧ pI q.ε (μ + x) - pI q.ε μ - k * x ≤ h.C * x^2 + K * ω^2 := fun x hx hx0 => by
    obtain ⟨a1, a2⟩ := ph.h48 μ x I0 hx hx0
    have a1' : h.c * x^2 - h.C / (tor (n+1)).N ≤ (layP D q.ε (tor (n+1))).pr β (μ + x) 0 0 - (layP D q.ε (tor (n+1))).pr β μ 0 0 - k * x := a1
    have a2' : (layP D q.ε (tor (n+1))).pr β (μ + x) 0 0 - (layP D q.ε (tor (n+1))).pr β μ 0 0 - k * x ≤ h.C * x^2 := a2
    obtain ⟨b1, b2⟩ := abs_le.mp (conn μ (one _ I0)); obtain ⟨d1, d2⟩ := abs_le.mp (conn _ (one _ hx))
    have : 0 ≤ h.C * ((n+1:ℕ):ℝ)⁻¹ := by positivity
    rw [ω2, hK]; constructor <;> linarith
  have w1 : |ω| ≤ ω := (abs_of_pos ω0).le
  have w2 : |(-ω)| ≤ ω := by rw [abs_neg]; exact w1
  have I1 := win ω (Or.inr w1); have I2 := win (-ω) (Or.inr w2); have Iv := win v (Or.inl hv)
  have sub : ∀ x, FHG.InI MD F q (n+1:ℕ) (μ + x) → m * x ≤ pI q.ε (μ + x) - pI q.ε μ := fun x hx => by have := hs (μ + x) (one _ hx); rw [add_sub_cancel_left] at this; linarith
  obtain ⟨u1, u2⟩ := sub_core (f := fun x => pI q.ε (μ + x) - pI q.ε μ) hc hC.le K0.le ω0 (sub _ I1) (sub _ I2) (h48 _ I1 (w1.trans ωv)).2 (by have := (h48 _ I2 (w2.trans ωv)).2; rwa [neg_sq] at this) (h48 v Iv vv0).1 (h48 v Iv vv0).2
  rw [ω2, ← hC'] at u1 u2
  have p1 : 0 ≤ (h.C + h.c/2 + 6 * CG + 3) * ((n+1:ℕ):ℝ)⁻¹ := by positivity
  have p2 : 0 ≤ (K + C' + 6 * CG + 3) * v^2 := by positivity
  refine ⟨one _ Iv, by linarith, by linarith, by linarith, fun ℓ hev hl T hT => ?_⟩
  have us3 : 3 ≤ D.g / (128 * q.ε^2) := by
    rw [le_div_iff₀ (by positivity)]; have : q.ε^2 ≤ q.ε := by nlinarith
    linarith
  have hu : |v/2| ≤ 1/2 := by rw [abs_div, abs_two]; linarith
  have z := up_Z1 hD (ε := q.ε) (u := v/2) R4n β1 (ph.z1 _ Iv) us3 (by show |v/2| + 1 ≤ D.g / (128 * q.ε^2); linarith)
  have z' : 3 * (β * Nn (n+1))⁻¹ ≤ 3 * ((n+1:ℕ):ℝ)⁻¹ := by
    refine mul_le_mul_of_nonneg_left (inv_anti₀ Rp ?_) (by norm_num)
    have : 1 ≤ Nn (n+1) := N1 R4n
    nlinarith
  have hug : |v/2| ≤ (modelP D pref).g0 / (64 * q.ε^2) := by
    show |v/2| ≤ D.g / (64 * q.ε^2)
    have : D.g / (64 * q.ε^2) = 2 * (D.g / (128 * q.ε^2)) := by field_simp; ring
    rw [this]; linarith
  have g1 := (hG q.ε e0 εG).1 (μ + v) (v/2) 0 (one _ Iv) le_rfl zero_le_one hug (tor ℓ) (tor (n+1)) (tor_ok hev hl) (tor_ok an.ev R4n) T β hT β1
  have g1' : |(layP D q.ε (tor ℓ)).pr T (μ + v) (v/2) 0 - (layP D q.ε (tor (n+1))).pr β (μ + v) (v/2) 0| ≤ CG * (2 * (ℓ:ℝ)⁻¹ + 2 * ((n+1:ℕ):ℝ)⁻¹ + T⁻¹ + β⁻¹) := by
    have i : ∀ L : ℕ, (tor L).inv = 2 * (L:ℝ)⁻¹ := fun L => by unfold FHG.Shape.inv FHG.tor; ring
    rw [i, i] at g1; exact g1
  have c := conn _ (one _ Iv)
  have i1 : 0 ≤ (ℓ:ℝ)⁻¹ := by positivity
  have i2 : 0 ≤ T⁻¹ := by positivity
  have bb := mul_le_mul_of_nonneg_left βi hCG.le
  have t1 : 0 ≤ (h.C + h.c/2 + K + C' + CG) * ((n+1:ℕ):ℝ)⁻¹ := by positivity
  have t2 : 0 ≤ (h.C + h.c/2 + K + C' + 4 * CG + 3) * (ℓ:ℝ)⁻¹ := by positivity
  have t3 : 0 ≤ (h.C + h.c/2 + K + C' + 5 * CG + 3) * T⁻¹ := by positivity
  obtain ⟨g2, g3⟩ := abs_le.mp g1'; obtain ⟨c2, c3⟩ := abs_le.mp c; obtain ⟨z2, z3⟩ := abs_le.mp (z.trans z')
  rw [abs_le]; constructor <;> nlinarith

lemma CoreAt.mono {c C c' C' δ δ' ε μ m v : ℝ} (h : CoreAt D pref c C δ ε μ m v) (hc : c' ≤ c) (hC : C ≤ C') (C0 : 0 ≤ C) (d0 : 0 ≤ δ) (hd : δ ≤ δ') : CoreAt D pref c' C' δ' ε μ m v := by
  obtain ⟨a, b, l, u, w⟩ := h
  have k : C * δ ≤ C' * δ' := mul_le_mul hC hd d0 (C0.trans hC)
  have k1 := mul_le_mul_of_nonneg_right hc (sq_nonneg v); have k2 := mul_le_mul_of_nonneg_right hC (sq_nonneg v)
  refine ⟨a, b, by linarith, by linarith, fun ℓ e h4 T hT => (w ℓ e h4 T hT).trans ?_⟩
  have i1 : 0 ≤ (ℓ:ℝ)⁻¹ := by positivity
  have i2 : 0 ≤ T⁻¹ := by positivity
  exact mul_le_mul hC (by linarith) (by linarith) (C0.trans hC)

/-- the slope is small on every side -/
lemma mu_small {F : Fix3} (hF : F.Ok) {t : Thr} {V : ℝ} (hV : 0 < V) (ht : 2 / V ≤ t.Df0) {q : Par} (hq : q.Ok F t) {d μ : ℝ} (hd : 1 ≤ d) (h : FHG.InI (modelP D pref) F q d μ) : |μ| ≤ V := by
  have h' : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * d ^ (-F.δμ) := h
  have p : d ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by have := hF.gpos; unfold Fix3.δμ; linarith)
  have e0 := hq.e0.1
  have a : 2 ≤ q.Df * V := by have := ht.trans hq.Df.1; rwa [div_le_iff₀ hV] at this
  have b := hq.e0.2.2
  have Dp : 0 < q.Df := by linarith [hq.Df.2]
  have : 2 * q.ε₀ ≤ V := by
    have : 2 * q.ε₀ * q.Df ≤ V * q.Df := by linarith
    exact le_of_mul_le_mul_right this Dp
  nlinarith

set_option maxHeartbeats 4000000 in
include hD in
/-- the two cases together -/
theorem core_all (h : HC) : ∃ c > 0, ∃ C > 0, ∃ v0 > 0, ∃ e1 > 0, ∃ T0 : ℝ, ∀ F : Fix3, F.Ok → ∀ t : Thr, T0 ≤ t.Df0 → t.em ≤ e1 → ∀ Cy > 0, ∃ d0 : ℝ, ∀ q : Par, q.Ok F t → ∀ L₁,
    ∀ μ m (d R : ℕ), 4 ≤ d → FHG.InI MD F q d μ → FHG.Sub MD q.ε μ m → FHG.AnchorHyp MD F q h L₁ d R →
    ∀ v, FHG.VOk F q L₁ v0 Cy d0 d v → CoreAt D pref c C ((R:ℝ)⁻¹ + FHG.brk F q L₁ d) q.ε μ m v := by
  obtain ⟨V, hV, V4, cs, hcs, Cs, hCs, es, hes, HS⟩ := coreS hD pref
  obtain ⟨cl, hcl, Cl, hCl, el, hel, HL⟩ := coreL hD pref h
  refine ⟨min cs cl, by positivity, Cs + Cl, by positivity, V, hV, min es el, by positivity, max 2 (2 / V), fun F hF t ht hem Cy hCy => ?_⟩
  obtain ⟨d0, hd0⟩ := HL F hF t ((le_max_left _ _).trans ht) (hem.trans (min_le_right _ _)) Cy hCy
  refine ⟨d0, fun q hq L₁ μ m d R h4 hμ hs hA v hv => ?_⟩
  have Ri : 0 ≤ (R:ℝ)⁻¹ := by positivity
  have e0 := hq.e.1
  unfold FHG.VOk at hv; unfold FHG.brk
  by_cases hd : (d:ℝ) ≤ FHG.Dst F q L₁
  · rw [if_pos hd] at hv ⊢
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    exact (HS q.ε e0 (hq.e.2.2.2.trans (hem.trans (min_le_left _ _))) μ m (mu_small pref hF hV ((le_max_right _ _).trans ht) hq d1 hμ) hs.1 v hv).mono pref (min_le_left _ _) (by linarith) hCs.le e0.le (by linarith)
  · rw [if_neg hd] at hv ⊢
    obtain ⟨β, an, ph⟩ := hA.2 (not_le.mp hd)
    exact (hd0 q hq μ m d R hv.2 ((le_max_left _ _).trans (not_le.mp hd).le) an.lo an.hi hμ hs.1 β an ph v hv.1).mono pref (min_le_right _ _) (by linarith) hCl.le Ri (by linarith)

lemma brk_nn {F : Fix3} {t : Thr} {q : Par} (hq : q.Ok F t) (L₁ : ℝ) (d : ℕ) : 0 ≤ FHG.brk F q L₁ d := by unfold FHG.brk; split_ifs; exacts [hq.e.1.le, le_rfl]
/-- the pressure of the doubled model without fields other than `v` -/
lemma Pd_err {CG : ℝ} (hCG : 0 < CG) {ε : ℝ} (hG : ∀ μ, |μ| ≤ 1 → ∀ L : ℕ, Even L → 4 ≤ L → ∀ β, 0 < β → |(layP D ε (tor L)).pr β μ 0 0 - pI ε μ| ≤ CG * ((L:ℝ)⁻¹ + β⁻¹))
    {τ : ℝ} (τ0 : 0 < τ) {d J : ℕ} (h4 : 4 ≤ d) (he : Even d) (hJ : d ≤ J) {x : ℝ} (hx : |x| ≤ 1) : |(layP D ε (tor d)).pr (τ * J) x 0 0 - pI ε x| ≤ CG * (1 + 1/τ) / d := by
  have dp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have Jd : (d:ℝ) ≤ J := by exact_mod_cast hJ
  refine (hG x hx d he h4 (τ * J) (mul_pos τ0 (by linarith))).trans ?_
  have : (τ * J)⁻¹ ≤ (τ * d)⁻¹ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left Jd τ0.le)
  calc _ ≤ CG * ((d:ℝ)⁻¹ + (τ * d)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCG.le
    _ = _ := by field_simp

set_option maxHeartbeats 4000000 in
include hD in
/-- **Theorem G.5 for the definite model** -/
theorem G_5_modelP : FHG.G_5 (modelP D pref) := by
  intro h
  obtain ⟨c0, hc0, C0, hC0, v0, hv0, e1, he1, T0, H⟩ := core_all hD pref h
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G1z hD pref
  have τ0 := hD.τpos
  set τ := D.τ with hτ
  obtain ⟨Cg, hCg⟩ : ∃ Cg, Cg = 2*C0 + 2*CG + 2*C0/τ + 2*τ*C0 := ⟨_, rfl⟩
  have q1 : 0 ≤ 2*C0/τ := by positivity
  have q2 : 0 ≤ 2*τ*C0 := by positivity
  have k1 : C0 ≤ Cg := by linarith
  have k2 : 2*C0 + 2*CG ≤ Cg := by linarith
  have k3 : 2*C0/τ ≤ Cg := by linarith
  have k4 : 2*τ*C0 ≤ Cg := by linarith
  refine ⟨min c0 (2*c0/τ), by positivity, Cg, by linarith, v0, hv0, fun θ t0 t1 => ⟨2*τ*(C0*(2/θ) + CG*(1+1/τ)), by positivity, fun F hF hθ hPτ => ?_⟩⟩
  refine ⟨⟨T0, fun _ _ _ _ => 1, min e1 eG, by positivity⟩, fun Cy hCy => ?_⟩
  obtain ⟨d0, hd0⟩ := H F hF ⟨T0, fun _ _ _ _ => 1, min e1 eG, by positivity⟩ le_rfl (min_le_left _ _) Cy hCy
  refine ⟨d0, fun q hq L₁ h7 μ m d J R h4 hT hμ hs hA => ?_⟩
  have cor := hd0 q hq L₁ μ m d R h4 hμ hs hA
  have bn := brk_nn hq L₁ d
  have e0 := hq.e.1
  have hG' := hG q.ε e0 (hq.e.2.2.2.trans (min_le_right _ _))
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have dp : (0:ℝ) < d := by linarith
  have R2 : (R:ℝ)⁻¹ ≤ 2/θ/d := by
    have := hA.1.2.1; rw [hθ] at this
    have : (R:ℝ)⁻¹ ≤ (θ*d/2)⁻¹ := inv_anti₀ (by positivity) this
    refine this.trans (le_of_eq (by field_simp))
  set B := FHG.brk F q L₁ d with hB
  have Ri : 0 ≤ (R:ℝ)⁻¹ := by positivity
  have mμ : ∀ v, CoreAt D pref c0 C0 ((R:ℝ)⁻¹ + B) q.ε μ m v → |μ| ≤ 1 := fun v hv => by
    have h' : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * (d:ℝ) ^ (-F.δμ) := hμ
    have p : (d:ℝ) ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos d1 (by have := hF.gpos; unfold Fix3.δμ; linarith)
    have L1 : 1 ≤ q.Λ := le_trans (one_le_pow₀ hq.Df.2) hq.Λ
    have : q.ε₀ ≤ 1/2 := by
      refine hq.e0.2.1.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (4 * q.Λ^2); nlinarith
    nlinarith [hq.e0.1]
  constructor
  · intro v hv ℓ hev hl T hT
    have k := cor v hv
    have m1 := mμ v k
    obtain ⟨a1, a2, a3, a4, a5⟩ := k
    have i1 : 0 ≤ (ℓ:ℝ)⁻¹ := by positivity
    have i2 : 0 ≤ T⁻¹ := by positivity
    have g1 := (hG' μ m1 ℓ hev hl).2 T (by linarith); have g2 := (hG' (μ+v) a1 ℓ hev hl).2 T (by linarith); have g3 := a5 ℓ hev hl T hT
    have ce : FHG.ee F q L₁ d R ℓ T = (R:ℝ)⁻¹ + (ℓ:ℝ)⁻¹ + T⁻¹ + B := rfl
    rw [ce]
    have cv : min c0 (2*c0/τ) * v^2 ≤ c0 * v^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg v)
    have Cv : C0 * v^2 ≤ Cg * v^2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg v)
    have Ce : (2*C0 + 2*CG) * ((R:ℝ)⁻¹ + (ℓ:ℝ)⁻¹ + T⁻¹ + B) ≤ Cg * ((R:ℝ)⁻¹ + (ℓ:ℝ)⁻¹ + T⁻¹ + B) := mul_le_mul_of_nonneg_right k2 (by linarith)
    have n1 := mul_nonneg hC0.le i1; have n2 := mul_nonneg hC0.le i2; have n3 := mul_nonneg hC0.le Ri; have n4 := mul_nonneg hC0.le bn
    have n5 := mul_nonneg hCG.le i1; have n6 := mul_nonneg hCG.le i2; have n7 := mul_nonneg hCG.le Ri; have n8 := mul_nonneg hCG.le bn
    obtain ⟨g1a, g1b⟩ := abs_le.mp g1; obtain ⟨g2a, g2b⟩ := abs_le.mp g2; obtain ⟨g3a, g3b⟩ := abs_le.mp g3
    simp only [mul_add, add_mul] at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show _ ≤ (layP D q.ε (tor ℓ)).pr T (μ + v) 0 0 - (layP D q.ε (tor ℓ)).pr T μ 0 0 - m * v; linarith
    · show (layP D q.ε (tor ℓ)).pr T (μ + v) 0 0 - (layP D q.ε (tor ℓ)).pr T μ 0 0 - m * v ≤ _; linarith
    · show _ ≤ (layP D q.ε (tor ℓ)).pr T (μ + v) (v/2) 0 - (layP D q.ε (tor ℓ)).pr T μ 0 0 - m * v; linarith
    · show (layP D q.ε (tor ℓ)).pr T (μ + v) (v/2) 0 - (layP D q.ε (tor ℓ)).pr T μ 0 0 - m * v ≤ _; linarith
  · intro v hv
    have hv' : FHG.VOk F q L₁ v0 Cy d0 d (v/τ) := hv
    obtain ⟨a1, a2, a3, a4, -⟩ := cor _ hv'
    have J0 : 0 < J := by have := hT.2.2.1; omega
    have er := Pd_err pref hCG (fun μ h L e h4 => (hG' μ h L e h4).2) τ0 h4 hT.1 hT.2.2.1 a1
    obtain ⟨n, rfl⟩ : ∃ n, d = n+1 := ⟨d-1, by omega⟩
    have P := (Pd_v pref hD (q := q) (μ := μ) (m := m) (v := v) (n := n) J0).1
    have pp : (FHG.prm (modelP D pref) F q μ m).p = 2 * τ * pI q.ε μ := by show 2 * F.X.P₀.τ * _ = _; rw [hPτ]; rfl
    rw [P, pp]
    have mv : m * v = τ * (m * (v/τ)) := by field_simp
    have vv : ∀ c : ℝ, 2 * τ * (c * (v/τ)^2) = 2 * c / τ * v^2 := fun c => by field_simp
    obtain ⟨Er, hEr⟩ : ∃ Er, Er = CG * (1 + 1/τ) / ((n+1:ℕ):ℝ) := ⟨_, rfl⟩
    rw [← hEr] at er
    obtain ⟨e1, e2⟩ := abs_le.mp er
    set X := (layP D q.ε (tor (n+1))).pr (τ * J) (μ + v/τ) 0 0 with hX
    have cr : C0 * ((R:ℝ)⁻¹ + B) ≤ C0 * (2/θ/((n+1:ℕ):ℝ)) + C0 * B := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hC0.le
    have l1 : c0 * (v/τ)^2 - (C0 * (2/θ/((n+1:ℕ):ℝ)) + C0 * B) - Er ≤ X - pI q.ε μ - m * (v/τ) := by linarith
    have l2 : X - pI q.ε μ - m * (v/τ) ≤ C0 * (v/τ)^2 + (C0 * (2/θ/((n+1:ℕ):ℝ)) + C0 * B) + Er := by linarith
    have l1' := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 2 * τ by positivity); have l2' := mul_le_mul_of_nonneg_left l2 (show 0 ≤ 2 * τ by positivity)
    have cd : 2*τ*(C0*(2/θ) + CG*(1+1/τ)) / ((n+1:ℕ):ℝ) = 2 * τ * (C0 * (2/θ/((n+1:ℕ):ℝ))) + 2 * τ * Er := by rw [hEr]; ring
    have cv : min c0 (2*c0/τ) * v^2 ≤ 2*c0/τ * v^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg v)
    have Cv : 2*C0/τ * v^2 ≤ Cg * v^2 := mul_le_mul_of_nonneg_right k3 (sq_nonneg v)
    have Cb : 2*τ*C0 * B ≤ Cg * B := mul_le_mul_of_nonneg_right k4 bn
    have w0 := vv c0; have w1 := vv C0
    have tot : 2 * τ * (X - pI q.ε μ - m * (v/τ)) = -(2*m*v) + 2*τ*X - 2*τ*pI q.ε μ := by rw [show 2*m*v = 2*(m*v) by ring, mv]; ring
    rw [tot] at l1' l2'
    simp only [mul_add, mul_sub] at l1' l2'
    rw [cd]
    constructor
    · show _ ≤ -(2*m*v) + 2*τ*X - 2*τ*pI q.ε μ; linarith
    · show -(2*m*v) + 2*τ*X - 2*τ*pI q.ε μ ≤ _; linarith
end FH.HX.U
#print axioms FH.HX.U.coreL
#print axioms FH.HX.U.G_5_modelP
