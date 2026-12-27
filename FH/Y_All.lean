/-
FH.Y_All: **Theorem 0.1 from the corrected list `Assumed` (namespace `FH.T.U.Y`; the `Assumed'`).** Text: the working text.md; line numbers in the field comments are those of FH.U_All.
Corrected against FH.U_All: Lemma D.8′ (`D_8'_c`, FH.Y_D8) and with it `Core_shellB`, `Core_shell17`, `Grid_ports`, `Core_coarse20`; `D_8A`, `Core_split8R` (half-actions only); `cmp` → `same`
(limit densities only); `f1` (threshold for `D_f`); `facts`, `f4b`; Parts B and C through FH.W_All. The old list was contradictory (FH.V_All).
No axioms, no `sorry`.
-/
import FH.Y_G
import FH.Y_F1
import FH.Y_D3
import FH.U_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U.Y
open FH FHG FH.HI FH.HR FH.T.U
set_option linter.unusedSectionVars false

/-- what is assumed about one good plaquette `D`, with the data `M` of Part G, the rank rule `(FH.W.rkF rk₀)` and the admitted lists of constants (`Item3`) -/
structure OnD [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (M : Model) : Prop where
  /-- GLUE: `D.τ > 0` -/
  tau : 0 < D.τ
  /-- GLUE: the rates, the gap and the exact traces of `M` are those of `D` -/
  tie : Tie D M
  /-- Parts B and C: 5 fields (FH.W_All) -/
  bc : FHGR.U.W.PartBC rk₀ M
  /-- the other inputs of Theorems G.8, G.9: 11 fields (FH.W_All) -/
  g9 : FHGR.U.W.RestG9 (pull (FH.W.rkF rk₀)) M
  /-- the rest of Part G: 17 fields -/
  core : FHGR.U.Y.CoreY (pull (FH.W.rkF rk₀)) M
  /-- RESULT (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` (item 5 of 0.8) -/
  eps2 : Eps2N (pull (FH.W.rkF rk₀)) M
  /-- STANDARD: a convex pressure has a subgradient -/
  sub : SubN M
  /-- RESULT: Lemma H.3, (G5), particle-hole symmetry: gives the constants `C_s, p_*` of (D1) -/
  near : ∃ gX C K em, 0 < em ∧ PureNear M gX C K em
  /-- RESULT (l. 3118 ff.): Theorem D.4 -/
  d4 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ s₀ t, D4all M F t s₀
  /-- RESULT: H.14, H.19, H.22(b) for the tori of Part G. The constants of Part H are microscopic -/
  partH : Tie D M → ∃ h : HC, PartHat (pull (FH.W.rkF rk₀)) M h
  /-- RESULT (l. 2167): Theorem H.1 with its hypotheses G.10, C.11 -/
  h1 : Tie D M → H1hypU (pull (FH.W.rkF rk₀)) D M
  /-- RESULT (l. 2587): Theorem H.21, given H.1 on the same window of slopes -/
  h21 : Tie D M → ∀ CT c Cβ, 0 < c → c < Cβ → ∃ Ctr, 0 ≤ Ctr ∧ ∀ μs > 0, ∀ ε1 > 0, ∀ L1, H_1 D CT μs ε1 c Cβ L1 → ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3
  /-- Part D, CORRECTED (9 fields of `DIn` of FH.Y_D3; the last one lists the 11+5+3+2 named statements of `Asm14R`, `Asm17`, `Asm19`, `Asm20` of FH.Y_PartD), for `ε₂^*` below a bound that depends on `h` only:
  constants, palette and `C_p` exist. PROVED from it (FH.U_D3): D.17, D.19, D.20 along the sequences of J.3 -/
  partD : ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0,
    ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), FH.T.U.Y.DIn (FH.W.rkF rk₀) M h e2s F Cs ps dc Pal Cp
  /-- STANDARD: measurability of the rank rule in the times -/
  meas : FH.U.MeasOk (FH.W.rkF rk₀)
  /-- RESULT: Lemma B.12 -/
  b12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Need_B_12 (XF F Cs ps)
  /-- RESULT: Theorem B.13 -/
  b13 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.W.B13F (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT (l. 3587): the frame of Lemma F.1 in the screened range, `D_f` above a threshold (CORRECTED); the frame is a near-cube with the constant `4𝖡+4b₀ ≤ k₀` of D.14 -/
  f1 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Y.Core_F1_frame (4 * (F.X.P₀.B : ℝ) + 4 * b₀) (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.6 -/
  f6 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.F_6 (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.12 -/
  f12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.F_12v (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.17, first claim -/
  f17 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.F_17av (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: the cut and the frame estimate in the proof of Theorem F.20; `A` is absolute -/
  f20 : ∃ A > 0, A ≤ 10 ^ 6 ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Core_F20_cut (FH.W.rkF rk₀) (XF F Cs ps) A
  /-- RESULT (l. 3887 ff.): Theorem F.22, ranges III, IV, for `η₀` below a bound that depends on the ellipticity only -/
  f22 : ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → F.X.η₀ ≤ η → ∀ Cs > 0, ∀ ps > 0, ∀ kmax, FH.U.Core_F22 (FH.W.rkF rk₀) (XF F Cs ps) kmax cq Cq
  /-- GLUE (0.8 item 3): the constants can be chosen in the order `C₁`; `η₀`; exponents; `d`; `C_adm` -/
  exF : ∀ C1 A : ℝ, 0 < C1 → 0 < A → ∀ η > 0, ∀ Cad : ℝ → ℝ, ∃ F : Fix3, FHGR.U.Adm3 F ∧ F.X.P₀.τ = M.τ ∧ F.X.C₁ = C1 ∧ F.X.η₀ ≤ η ∧ Cad F.X.P₀.σ ≤ F.X.Cadm ∧
    F.X.d ≤ 1 / 20 ∧ A * F.X.d ≤ 1 / 4 ∧ A * F.X.d ^ F.X.P₀.σ ≤ 1 / 8

/-- **All assumptions left** -/
structure Assumed : Prop where
  /-- RESULT (computer-assisted): Lemma A.1, `D` = the plaquette data -/
  a1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r
  /-- RESULT (l. 2074): Lemma I.15 -/
  i15 : I_15
  /-- STANDARD: Sobolev space, traces, Poincare inequality on the cube -/
  sob : FHE.Sob
  /-- STANDARD: Lemma E.11 (Riesz representation, Neumann problem) -/
  e11 : FHE.E_11
  /-- RESULT (l. 1590): Lemma E.12 -/
  e12 : FHE.E_12
  /-- RESULT (l. 1644): Theorem E.15(3), duality -/
  e15 : FHE.E_15_3
  /-- the record of each good plaquette; `Item3`, `rk`, `M` are chosen before all other constants -/
  onD : ∀ D : Local, D.Good → ∃ (_ : FHGR.U.Item3) (rk₀ : FH.B.RankRule) (M : Model), OnD D rk₀ M

theorem left_of (a : Assumed) {D : Local} [FHGR.U.Item3] {rk₀ : FH.B.RankRule} {M : Model} (o : OnD D rk₀ M) :
    ∃ CT c Cβ, 0 ≤ CT ∧ 0 < c ∧ ∃ Ctr εH, 0 ≤ Ctr ∧ 0 < εH ∧ HInput D CT Ctr c Cβ εH := by
  have hM := o.g9.ok
  set rk := FH.W.rkF rk₀ with hrk
  have hwf : FH.U.Need_WF rk := FHGR.U.W.field_wf o.bc
  obtain ⟨CT, hCT, h1⟩ := o.h1 o.tie
  obtain ⟨Ctr, hCtr, h21⟩ := o.h21 o.tie CT 1 2 one_pos (by norm_num)
  refine ⟨CT, 1, 2, hCT.le, one_pos, ?_⟩
  suffices ∃ εH > 0, HInput D CT Ctr 1 2 εH by obtain ⟨e, h, H⟩ := this; exact ⟨Ctr, e, hCtr, h, H⟩
  -- microscopic constants
  obtain ⟨h, pH⟩ := o.partH o.tie
  obtain ⟨g9, g10, c11, c11t, gG⟩ := FHGR.U.Y.partGY o.bc o.g9 o.core
  obtain ⟨Cper, hCp, e2s', he2', g17, -, -, g20, cq, hcq, hd⟩ := gG h
  obtain ⟨e2D, heD, hDD⟩ := o.partD h
  set e2s := min e2s' e2D
  have he2 : 0 < e2s := lt_min he2' heD
  have hee : e2s ≤ e2s' := min_le_left _ _
  obtain ⟨gX, Cn, Kn, em, hem, hn⟩ := o.near
  obtain ⟨Cs, hCs, ps, hps, st⟩ := stdN_of hM hem hn
  have st' : StdAt M Cs ps := fun F hF hτ => st F hF.ok hτ
  obtain ⟨A, hA, -, f20⟩ := o.f20
  obtain ⟨Cq, hd⟩ := hd (8 * Cper)
  obtain ⟨η, hη, f22⟩ := o.f22 cq Cq hcq
  have e13 := FHE.E13fun_of a.sob a.e12
  have e151 := FHE.F_E_15_1 a.sob (FHE.E_15_1_of a.sob a.e11 a.e15)
  -- `C` of Lemma F.1 as a function of `σ`
  have hf1 : ∀ σ : ℝ, ∃ C : ℝ, 0 < σ → σ < 1 → ∀ kmax kf : ℝ, (b₀ / 2 : ℝ) ≤ kmax → kf ≤ kmax → ∀ X : Fixd, FixOk X → X.P₀.σ = σ → FH.U.Need_B_12 X →
      FH.U.Y.Core_F1_frame kf rk X → FH.U.Y.F_1a rk X kmax cq Cq C := fun σ => by
    by_cases hs : 0 < σ ∧ σ < 1
    · obtain ⟨C, -, H⟩ := FH.U.Y.F_1a_cite (rk := rk) (Cq := Cq) hcq (FHE.F_E_13 a.sob e13 hs.1 hs.2) e151
      exact ⟨C, fun _ _ => H⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose Cad hf1 using hf1
  -- the constants of item 3
  obtain ⟨F, aF, hτ, hC1, hη0, hCad, hd1, hd2, hd3⟩ := o.exF (8 * Cper) A (by positivity) hA η hη Cad
  have hF : F.Ok := aF.ok
  have hX : FixOk (XF F Cs ps) := XF_ok hF hCs hps
  obtain ⟨s₀, t4, h4⟩ := o.d4 F aF hτ
  obtain ⟨dc, Pal, Cp, hDI⟩ := hDD e2s he2 (min_le_right _ _) F aF hτ Cs hCs ps hps
  have hfr := o.f1 F aF hτ Cs hCs ps hps
  set kmin : ℝ := 4 * (F.X.P₀.B : ℝ) + 4 * b₀
  have kb : ∀ k, kmin ≤ k → (b₀ / 2 : ℝ) ≤ k := fun k hk => by
    have : (0 : ℝ) ≤ F.X.P₀.B := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
    have : kmin = 4 * (F.X.P₀.B : ℝ) + 4 * b₀ := rfl
    linarith
  have b8 := FH.U.B_8_proof rk _ hX
  have b12 := o.b12 F aF hτ Cs hCs ps hps
  have f12 := o.f12 F aF hτ Cs hCs ps hps
  have f17 := o.f17 F aF hτ Cs hCs ps hps
  have g11 := hX.g11
  have f1a := hf1 (XF F Cs ps).P₀.σ g11.1 (by linarith [hX.g1, hX.pos.2.2.1, g11.2.1, hX.g12.2.2, θ_pos hX])
  have f1b : ∀ k, kmin ≤ k → FH.U.Y.F_1b rk (XF F Cs ps) k cq Cq := fun k hk => FH.U.Y.F_1b_cite hX hk e151 b12 hfr
  have f17c := FH.U.F_17c_cite hX o.meas b8 hwf f17 (FH.U.F_17b_cite hX o.meas b8 f12)
  have t20 : F_20t rk (XF F Cs ps) (1 - A * F.X.d) := FH.U.F_20_cite hX hA hd1 hd2 hd3 f17c (f20 F aF hτ Cs hCs ps hps)
  have t22 : ∀ k, kmin ≤ k → F_22t rk (XF F Cs ps) k cq Cq := fun k hk => FH.U.Y.F_22_cite hX o.meas b8 hwf (FHGR.U.W.field_caps o.bc _) (FHGR.U.W.field_b13 hX (o.b13 F aF hτ Cs hCs ps hps)) (f1b k hk)
    (o.f6 F aF hτ Cs hCs ps hps) f12 f17 (f22 F aF hτ hη0 Cs hCs ps hps k)
  have hdp : 0 < F.X.d := hF.x.dd.1
  obtain ⟨tH, h1⟩ := h1 F aF hτ
  exact HInput_all hM hCs hps st'
    (fun F aF hτ => (FH.U.F_19_all (XF_ok aF.ok hCs hps) o.meas (FH.U.B_8_proof rk _ (XF_ok aF.ok hCs hps)) hwf (o.f12 F aF hτ Cs hCs ps hps) (o.f17 F aF hτ Cs hCs ps hps)).2)
    c11 c11t o.eps2 o.sub g9 g10 pH he2 (g17c_mono hee (g17c_of g17)) (g20c_mono hee (g20c_of g20)) (dens_mono hee hd) hF aF hτ hC1 hC1.ge ⟨t4, h4⟩ (v := 1 - A * F.X.d) (by linarith) (by nlinarith)
    (fun k hk => FH.U.Y.F_1t_of (f1a k kmin (kb k hk) hk _ hX rfl b12 hfr) hCad) t20 t22 (FH.T.U.Y.dnamed_of hM o.eps2 he2 hCs hps st' hF aF hτ ⟨t4, h4⟩ hDI) o.tau one_pos (by norm_num) ⟨tH, fun q => h1 q 1 2 one_pos⟩ h21

/-- **THEOREM 0.1** (the concrete statement) from `Assumed` -/
theorem Theorem_0_1_of_assumed (a : Assumed) : FH.A.Theorem_0_1 := by
  refine Theorem_0_1_of a.a1 fun D hD => ?_
  obtain ⟨i, rk₀, M, o⟩ := a.onD D hD
  obtain ⟨CT, c, Cβ, hCT, hc, Ctr, εH, hCtr, hε, hH⟩ := left_of a o
  obtain ⟨C1, ε1, hC1, hε1, i1⟩ := FH.HX.I_1_proof hD
  obtain ⟨C3, ε3, hC3, hε3, h3⟩ := I_3_proof hD hC1 hCtr hε1 i1 (I_6a_of FH.HX.I_6_proof)
  obtain ⟨C0, hC0, i14⟩ := FH.HX13.I_14_proof hD
  exact I_16_of' hD hc hCT hCtr ⟨hε, hε1, hε3, hε3, lt_min hε3 one_pos⟩ ⟨hC1, hC3, by positivity, by positivity⟩ hH i1 (I_2_proof hD) h3
    (I_11_of FH.HX.I_7_proof FH.HX.I_8_proof FH.HX.I_9_proof) (I_12_of FH.HX.I_7_proof FH.HX.I_8_proof FH.HX.I_10_proof) (FH.HX13.I_13_proof hD hC3 h3) (i14 hC3 h3) a.i15

#print axioms Theorem_0_1_of_assumed
end FH.T.U.Y
