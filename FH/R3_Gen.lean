/-
FH.R3_Gen: **Theorem 0.1 from the list `Assumed` of the third repair (namespace `FH.T.U.R3G`), for SOME model `M` of Part G; FH.R3_All states the list for the definite model `FH.P.modelP D pref`.** Text: the working text.md.  the. Changed HERE: `f20`, `f22`, `exF` (words "R3" below). Changed through edited definitions: `rev` in `PotOkM`, `Shape`, `PotOk` (only for
`RevSafe` histories), one subgradient `m(ε,μ)` for each slope (`FHG.mOf`, `FHG.Sub`), `SepC` (new faces only), `CutConv` in `Core_shellB` and `Core_fill14`.
No axioms, no `sorry`.
-/
import FH.X_All
import FH.R3_F20
import FH.X_G
import FH.X_F1
import FH.X_D3
import FH.X_HG
import FH.HX_I15
import FH.Y_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U.R3G
open FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X
set_option linter.unusedSectionVars false

/-- the constants fixed before `K` (0.8, item 3): `K`, the constant `C₀` of test 7 and all later ones are erased. A threshold for `K` may read only these -/
def preK (X : FHG.Fixd) : FHG.Fixd := { X with P₀ := { X.P₀ with K := 0, C₀ := 0 }, Cadm := 0, C4 := 0, Cst := 0, pst := 0 }

/-- what is assumed about one good plaquette `D`, with the data `M` of Part G, the rank rule `(FH.W.rkF rk₀)` and the admitted lists of constants (`Item3`) -/
structure OnD [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (M : Model) (Ca : ℝ) : Prop where
  /-- a constant for the additive shift of the energy -/
  ca : 0 ≤ Ca
  /-- GLUE: the rates and the gap of `M` are those of `D`; at every even circumference the matrices of `M` are unitarily equivalent to the Hamiltonian up to `c·N`, `|c| ≤ C_a ε` (FH.HX_SC). Gives `Tie D M` -/
  tie : TieS D M Ca
  /-- Parts B and C: 5 fields (FH.W_All) -/
  bc : FHGR.U.W.PartBC rk₀ M
  /-- the other inputs of Theorems G.8, G.9: 11 fields (FH.X_G; CORRECTED `scr7`, `cmp7`, `term7`: `m ∈ ∂p_∞(μ)`) -/
  g9 : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) M
  /-- the rest of Part G: 17 fields (FH.X_G; CORRECTED `rules`, `shell`, `holZ`: (A1) for the prefix) -/
  core : FHGR.U.X.CoreX (pull (FH.W.rkF rk₀)) M
  /-- RESULT (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` (item 5 of 0.8) -/
  eps2 : Eps2N (pull (FH.W.rkF rk₀)) M
  /-- RESULT: Lemma G.1. With `tie` and `g4` it gives the subgradients of `p_∞` for small `ε` and the constants of (D1) (FH.HX_SF) -/
  g1 : FHG.G_1 M
  /-- RESULT (l. 3118 ff.): Theorem D.4 -/
  d4 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ s₀ t, D4all M F t s₀
  /-- RESULT (l. 2167): Theorem H.1 with its hypotheses G.10, C.11 -/
  h1 : H1hypU (pull (FH.W.rkF rk₀)) D M
  /-- RESULT (l. 2416): Theorem H.14, `N ≤ β ≤ N⁴`, with (J1), G.10, C.11 at the slope (, l. 2162) -/
  h14 : H14x (pull (FH.W.rkF rk₀)) D M
  /-- RESULT (l. 2438): Proposition H.15, `N ≤ β ≤ N⁴`, with the same hypotheses; `K` after `C_T1` -/
  h15 : H15x (pull (FH.W.rkF rk₀)) D M
  /-- RESULT (l. 2483): Theorem H.16, both ranges, with the same hypotheses. H.14 to H.16 give `PartHat` (FH.HX_SF) and H.21 (FH.X_HG) -/
  h16 : H16x (pull (FH.W.rkF rk₀)) D M
  /-- Part D, CORRECTED (8 fields of `DIn` of FH.X_D3, `meas` removed; the last one lists the 11+5+3+2 named statements of `Asm14R`, `Asm17`, `Asm19`, `Asm20` of FH.Y_PartD), for `ε₂^*` below a bound that depends on `h` only:
  constants, palette and `C_p` exist. PROVED from it (FH.U_D3): D.17, D.19, D.20 along the sequences of J.3 -/
  partD : ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
    ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), FH.T.U.X.DIn (FH.W.rkF rk₀) M h e2s F Cs ps dc Pal Cp
  /-- STANDARD: measurability of the rank rule in the times -/
  meas : FH.U.MeasOk (FH.W.rkF rk₀)
  /-- RESULT: Lemma B.12; CORRECTED: `ε₀ ≤ 1`, and in all fields with `Cs, ps`: these are constants of (D1) for `M` (`StdAt`) -/
  b12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps → FH.U.X.Need_B_12 (XF F Cs ps)
  /-- RESULT: Theorem B.13; CORRECTED: `ν` in its window -/
  b13 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps → FH.U.X.B13F (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT (l. 3587): the frame of Lemma F.1 in the screened range, `D_f` above a threshold (CORRECTED); the frame is a near-cube with the constant `4𝖡+4b₀ ≤ k₀` of D.14 -/
  f1 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps → FH.U.Y.Core_F1_frame (4 * (F.X.P₀.B : ℝ) + 4 * b₀) (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.6; CORRECTED: given Lemma F.1 at `D` -/
  f6 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps → FH.U.X.F_6 (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.12 -/
  f12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps → FH.U.F_12v (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.17, first claim -/
  f17 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps → FH.U.F_17av (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: the cut and the frame estimate in the proof of Theorem F.20. R3 (0.8 item 3, l. 3872 , (J3) l. 3972): the frame is priced with `max(C₁, C_bare)`; the constant `C_σ` of the
  term `C_σ(1+C₂)d^σ D^{2+σ}` may depend on `σ`; `A` (the `C` of `Cd`) is absolute; `Cb = C_bare` does not depend on the exponents -/
  f20 : ∃ A > 0, ∃ Af > 0, ∃ Cb ≥ 0, ∃ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
    FH.U.R3.Core_F20_cut (FH.W.rkF rk₀) (XF F Cs ps) A Af Cb (Cσ F.X.P₀.σ)
  /-- RESULT (l. 3887 ff.): Theorem F.22, ranges III, IV, for `η₀` below a bound that depends on the ellipticity only. R3: `K` above a threshold that depends on the constants fixed before `K`
  ("For `K` large", trace test, l. 3884, l. 3909; 0.8 item 3); near-cubes with `kmax ≥ 4𝖡+4b₀` only (the class of D.14, D.17) -/
  f22 : ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∃ Kt : FHG.Fixd → ℝ, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → F.X.η₀ ≤ η → Kt (preK F.X) ≤ F.X.P₀.K → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
    ∀ kmax, 4 * (F.X.P₀.B : ℝ) + 4 * b₀ ≤ kmax → FH.U.X.Core_F22 (FH.W.rkF rk₀) (XF F Cs ps) kmax cq Cq
  /-- GLUE (0.8 item 3): the constants can be chosen in the order `C₁`; `η₀`; exponents; `d`; `K`; `C_adm`. R3: the conditions on `d` are those of the text, `C_σ(1+C₂)d^σ ≤ C₂/4` and
  `C d max(C₁, C_bare) ≤ C₁/4`; `K` above any threshold that reads the constants before it -/
  exF : ∀ C1 A Cb : ℝ, 0 < C1 → 0 < A → 0 ≤ Cb → ∀ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) → ∀ η > 0, ∀ (Kt : FHG.Fixd → ℝ) (Cad : ℝ → ℝ), ∃ F : Fix3, FHGR.U.Adm3 F ∧ F.X.P₀.τ = M.τ ∧ F.X.C₁ = C1 ∧
    F.X.η₀ ≤ η ∧ Kt (preK F.X) ≤ F.X.P₀.K ∧ Cad F.X.P₀.σ ≤ F.X.Cadm ∧
    F.X.d ≤ 1 / 20 ∧ A * F.X.d ≤ 1 / 4 ∧ A * F.X.d * max C1 Cb ≤ C1 / 4 ∧ Cσ F.X.P₀.σ * (1 + F.X.C₂) * F.X.d ^ F.X.P₀.σ ≤ F.X.C₂ / 4

/-- **All assumptions left** -/
structure Assumed : Prop where
  /-- STANDARD: Sobolev space, traces, Poincare inequality on the cube -/
  sob : FHE.Sob
  /-- STANDARD: Lemma E.11 (Riesz representation, Neumann problem) -/
  e11 : FHE.E_11
  /-- RESULT (l. 1590): Lemma E.12 -/
  e12 : FHE.E_12
  /-- RESULT (l. 1644): Theorem E.15(3), duality -/
  e15 : FHE.E_15_3
  /-- RESULT: Lemma G.4, (G5) for the pure model -/
  g4 : FHG.G_4
  /-- RESULT: Proposition H.15 for the pure model -/
  h15p : H15p
  /-- the record of each good plaquette; `Item3`, `rk`, `M` are chosen before all other constants -/
  onD : ∀ D : Local, D.Good → ∃ (_ : FHGR.U.Item3) (rk₀ : FH.B.RankRule) (M : Model) (Ca : ℝ), OnD D rk₀ M Ca

theorem left_of (a : Assumed) {D : Local} (hD : D.Good) [FHGR.U.Item3] {rk₀ : FH.B.RankRule} {M : Model} {Ca : ℝ} (o : OnD D rk₀ M Ca) :
    ∃ CT c Cβ, 0 ≤ CT ∧ 0 < c ∧ ∃ Ctr εH, 0 ≤ Ctr ∧ 0 < εH ∧ HInput D CT Ctr c Cβ εH := by
  have hM := o.g9.ok
  set rk := FH.W.rkF rk₀ with hrk
  have hwf : FH.U.Need_WF rk := FHGR.U.W.field_wf o.bc
  obtain ⟨CT, hCT, h1⟩ := H1x_of o.h1
  obtain ⟨K, h15⟩ := o.h15 CT hCT
  obtain ⟨CT3, h16⟩ := o.h16 1 2 one_pos (by norm_num)
  obtain ⟨Ctr, hCtr, h21⟩ := fill21 hD a.h15p CT3 (c := 1) (Cβ := 2) one_pos
  refine ⟨CT, 1, 2, hCT.le, one_pos, ?_⟩
  suffices ∃ εH > 0, HInput D CT Ctr 1 2 εH by obtain ⟨e, h, H⟩ := this; exact ⟨Ctr, e, hCtr, h, H⟩
  -- microscopic constants
  obtain ⟨h, pH⟩ := partH_of' hD hM o.tie o.g1 o.h1 (H14w_of o.h14) (H15w_of o.h15) (H16w_of o.h16)
  obtain ⟨g9, g10, c11, c11t, gG⟩ := FHGR.U.X.partGX o.bc o.g9 o.core
  obtain ⟨Cper, hCp, e2s', he2', g17, -, -, g20, cq, hcq, hd⟩ := gG h
  obtain ⟨e2D, heD, hDD⟩ := o.partD h
  set e2s := min e2s' e2D
  have he2 : 0 < e2s := lt_min he2' heD
  have hee : e2s ≤ e2s' := min_le_left _ _
  obtain ⟨gX, Cn, Kn, em, hem, hn⟩ := near_of_TieS hD o.ca o.tie o.g1 a.g4
  obtain ⟨Cs, hCs, ps, hps, st⟩ := stdN_of hM hem hn
  have st' : StdAt M Cs ps := fun F hF hτ => st F hF.ok hτ
  obtain ⟨A, hA, Af, hAf, Cb, hCb, Cσ, hCσ, f20⟩ := o.f20
  obtain ⟨Cq, hd⟩ := hd (8 * Cper)
  obtain ⟨η, hη, Kt, f22⟩ := o.f22 cq Cq hcq
  have e13 := FHE.E13fun_of a.sob a.e12
  have e151 := FHE.F_E_15_1 a.sob (FHE.E_15_1_of a.sob a.e11 a.e15)
  -- `C` of Lemma F.1 as a function of `σ`
  have hf1 : ∀ σ : ℝ, ∃ C : ℝ, 0 < σ → σ < 1 → ∀ kmax kf : ℝ, (b₀ / 2 : ℝ) ≤ kmax → kf ≤ kmax → ∀ X : Fixd, FixOk X → X.P₀.σ = σ → FH.U.X.Need_B_12 X →
      FH.U.Y.Core_F1_frame kf rk X → FH.U.Y.F_1a rk X kmax cq Cq C := fun σ => by
    by_cases hs : 0 < σ ∧ σ < 1
    · obtain ⟨C, -, H⟩ := FH.U.X.F_1a_cite (rk := rk) (Cq := Cq) hcq (FHE.F_E_13 a.sob e13 hs.1 hs.2) e151
      exact ⟨C, fun _ _ => H⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose Cad hf1 using hf1
  -- the constants of item 3
  obtain ⟨F, aF, hτ, hC1, hη0, hKt, hCad, hd1, hdA, hdAf, hd3⟩ := o.exF (8 * Cper) (max A Af) Cb
    (by positivity) (hA.trans_le (le_max_left _ _)) hCb Cσ hCσ η hη Kt Cad
  rw [← hC1] at hdAf
  have hd2 : A * F.X.d ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (le_max_left A Af) aF.ok.x.dd.1.le).trans hdA
  have hd2' : Af * F.X.d * max F.X.C₁ Cb ≤ F.X.C₁ / 4 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right A Af) aF.ok.x.dd.1.le)
      (hCb.trans (le_max_right _ _))).trans hdAf
  have hF : F.Ok := aF.ok
  have hX : FixOk (XF F Cs ps) := XF_ok hF hCs hps
  obtain ⟨s₀, t4, h4⟩ := o.d4 F aF hτ
  obtain ⟨dc, Pal, Cp, hDI⟩ := hDD e2s he2 (min_le_right _ _) F aF hτ Cs hCs ps hps st'
  have hfr := o.f1 F aF hτ Cs hCs ps hps st'
  set kmin : ℝ := 4 * (F.X.P₀.B : ℝ) + 4 * b₀
  have kb : ∀ k, kmin ≤ k → (b₀ / 2 : ℝ) ≤ k := fun k hk => by
    have : (0 : ℝ) ≤ F.X.P₀.B := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
    have : kmin = 4 * (F.X.P₀.B : ℝ) + 4 * b₀ := rfl
    linarith
  have b8 := FH.U.B_8_proof rk _ hX
  have b12 := o.b12 F aF hτ Cs hCs ps hps st'
  have f12 := o.f12 F aF hτ Cs hCs ps hps st'
  have f17 := o.f17 F aF hτ Cs hCs ps hps st'
  have g11 := hX.g11
  have f1a := hf1 (XF F Cs ps).P₀.σ g11.1 (by linarith [hX.g1, hX.pos.2.2.1, g11.2.1, hX.g12.2.2, θ_pos hX])
  have f1b : ∀ k, kmin ≤ k → FH.U.Y.F_1b rk (XF F Cs ps) k cq Cq := fun k hk => FH.U.X.F_1b_cite hX hk e151 b12 hfr
  have f17c := FH.U.F_17c_cite hX o.meas b8 hwf f17 (FH.U.F_17b_cite hX o.meas b8 f12)
  have t20 : F_20t rk (XF F Cs ps) (1 - A * F.X.d) := FH.U.R3.F_20_cite hX hA hd1 hd2 hd2' hd3 f17c (f20 F aF hτ Cs hCs ps hps st')
  have t22 : ∀ k, kmin ≤ k → F_22t rk (XF F Cs ps) k cq Cq := fun k hk => FH.U.X.F_22_cite hX o.meas b8 hwf (FHGR.U.W.field_caps o.bc _) (FH.U.X.need_B13 hX (o.b13 F aF hτ Cs hCs ps hps st')) (f1b k hk)
    (o.f6 F aF hτ Cs hCs ps hps st') f12 f17 (f22 F aF hτ hη0 hKt Cs hCs ps hps st' k hk)
  have hdp : 0 < F.X.d := hF.x.dd.1
  exact FH.T.U.X.HInput_all hM hCs hps st'
    (fun F aF hτ => (FH.U.F_19_all (XF_ok aF.ok hCs hps) o.meas (FH.U.B_8_proof rk _ (XF_ok aF.ok hCs hps)) hwf (o.f12 F aF hτ Cs hCs ps hps st') (o.f17 F aF hτ Cs hCs ps hps st')).2)
    c11 c11t o.eps2 (SubE_of_G1 o.tie o.g1) g9 g10 pH he2 (g17c_mono hee (g17c_of g17)) (g20c_mono hee (g20c_of g20)) (dens_mono hee hd) hF aF hτ hC1 hC1.ge ⟨t4, h4⟩ (v := 1 - A * F.X.d) (by linarith) (by nlinarith)
    (fun k hk => FH.U.Y.F_1t_of (f1a k kmin (kb k hk) hk _ hX rfl b12 hfr) hCad) t20 t22 (FH.T.U.X.dnamed_of hM o.eps2 he2 hCs hps st' hF aF hτ ⟨t4, h4⟩ hDI) hD.τpos one_pos (by norm_num) hD (h1 1 2 one_pos) o.h14 h15 h16 (h21 CT K)

/-- **THEOREM 0.1** (the concrete statement) from `Assumed` -/
theorem Theorem_0_1_of_assumed (a : Assumed) : FH.A.Theorem_0_1 := by
  refine Theorem_0_1_of A1_proof fun D hD => ?_
  obtain ⟨i, rk₀, M, Ca, o⟩ := a.onD D hD
  obtain ⟨CT, c, Cβ, hCT, hc, Ctr, εH, hCtr, hε, hH⟩ := left_of a hD o
  obtain ⟨C1, ε1, hC1, hε1, i1⟩ := FH.HX.I_1_proof hD
  obtain ⟨C3, ε3, hC3, hε3, h3⟩ := I_3_proof hD hC1 hCtr hε1 i1 (I_6a_of FH.HX.I_6_proof)
  obtain ⟨C0, hC0, i14⟩ := FH.HX13.I_14_proof hD
  exact I_16_of' hD hc hCT hCtr ⟨hε, hε1, hε3, hε3, lt_min hε3 one_pos⟩ ⟨hC1, hC3, by positivity, by positivity⟩ hH i1 (I_2_proof hD) h3
    (I_11_of FH.HX.I_7_proof FH.HX.I_8_proof FH.HX.I_9_proof) (I_12_of FH.HX.I_7_proof FH.HX.I_8_proof FH.HX.I_10_proof) (FH.HX13.I_13_proof hD hC3 h3) (i14 hC3 h3) I_15_proof

#print axioms Theorem_0_1_of_assumed
end FH.T.U.R3G
