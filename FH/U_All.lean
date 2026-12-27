/-
FH.U_All: **Theorem 0.1 (the concrete statement `FH.A.Theorem_0_1`) from one structure `Assumed`** that lists every assumption still left.
Lines: the working text.md. Each field is marked STANDARD (a fact outside the text), RESULT (stated in the text, not proved in Lean) or GLUE.
Structure: `Assumed` has 6 fields about the plane model and Part E and, for each good plaquette `D`, one record `OnD`; `OnD.core` has the 33 fields of
`FHGR.U.CoreU` (Part G), `OnD.partD` the fields of `DIn` (FH.U_D3) with the named statements of Part D. Lemmas B.8 (FH.U_B8) and I.1 (FH.HX_I1) are proved.
NOT JOINED: B.10, B.12, B.13, C.11 are named in the types of Parts F and G, not derived from the statements of Parts B and C; H.14, H.19, H.22(b), H.1, H.21 are
named as `PartHat`, `H1hypU`, `H_21`, not derived from the matrix model of FH.HR. Nothing refuted by FH.Q_M, FH.Q_Pure is used (`FHGR.Core`, `partG` are not imported here as hypotheses).
NOT ENCODED: that the data `M.pref` of `FHG.Model` is the output of Part C (`FHC`): the fields on the prefix are asked of `M.pref`.
No axioms, no `sorry`.
-/
import FH.U_GAll
import FH.U_T3
import FH.U_D3
import FH.U_B8
import FH.HX_All
import FH.HX_I1
import FH.U_I14
import FH.ER_E15
import FH.ER_CmpF
import FH.T_Std
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FHG FH.HI FH.HR
set_option linter.unusedSectionVars false

/-- Theorem H.1 with its hypotheses (repaired notions of Theorem G.10 and of the prefix); order of constants as in `FH.HR.H1hyp` -/
def H1hypU [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (M : Model) : Prop :=
  ∃ CT : ℝ, 0 < CT ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ (q : Par) (c Cβ : ℝ), 0 < c → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
    ∀ μ m, |μ| ≤ 1 → FHG.InI M F q L μ → FHG.Sub M ε μ m → FH.T.U.TopWithLC rk M F { q with ε := ε } μ m L →
      FHGR.U.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L) →
    ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT ε μ β h L j

/-! ## `ε₂^*` may be decreased -/
theorem hyp14_mono {M : Model} {F : Fix3} {q : Par} {h : HC} {a b L₁ μ : ℝ} {d J : ℕ} (hab : a ≤ b) (H : FHGR.Hyp14 M F q h a L₁ μ d J) : FHGR.Hyp14 M F q h b L₁ μ d J := by
  obtain ⟨x, y, e, e1, z⟩ := H; exact ⟨x, y, e, e1.trans hab, z⟩
theorem seqG_mono [FHGR.U.Item3] {rk : FHG.RankRule} {M : Model} {F : Fix3} {t : Thr} {h : HC} {a b s₀ : ℝ} (hab : a ≤ b) {c : ℕ → FHGR.Mem} (H : FHGR.U.SeqG rk M F t h a s₀ c) :
    FHGR.U.SeqG rk M F t h b s₀ c :=
  ⟨H.top, H.pri, H.slope, fun f f0 f1 => (H.h14 f f0 f1).mono fun n hn d J x y z => hyp14_mono hab (hn d J x y z)⟩
theorem g17c_mono [FHGR.U.Item3] {rk : FHG.RankRule} {M : Model} {h : HC} {C a b : ℝ} (hab : a ≤ b) (H : G_17c rk M h C b) : G_17c rk M h C a := by
  intro F hF hτ s₀
  obtain ⟨t, k⟩ := H F hF hτ s₀
  refine ⟨t, fun hC => ?_⟩
  obtain ⟨e, e0, e1, D0, k⟩ := k hC
  exact ⟨e, e0, e1, D0, fun q L₁ μ m D a1 a2 a3 a4 a5 => k q L₁ μ m D a1 a2 a3 a4 fun d x y z => hyp14_mono hab (a5 d x y z)⟩
theorem g20c_mono [FHGR.U.Item3] {rk : FHG.RankRule} {M : Model} {h : HC} {a b : ℝ} (hab : a ≤ b) (H : G_20c rk M h b) : G_20c rk M h a := by
  intro F hF hτ s₀
  obtain ⟨t, k⟩ := H F hF hτ s₀
  exact ⟨t, fun c hc => k c (seqG_mono hab hc)⟩
theorem dens_mono [FHGR.U.Item3] {rk : RankRule} {M : Model} {h : HC} {a b C1 cq Cq : ℝ} (hab : a ≤ b) (H : DensN (pull rk) M h b C1 cq Cq) : DensN (pull rk) M h a C1 cq Cq := by
  intro F hF hτ hC s₀
  obtain ⟨t, k⟩ := H F hF hτ hC s₀
  exact ⟨t, fun c hc => k c (seqG_mono hab hc)⟩
/-- what is assumed about one good plaquette `D`, with the data `M` of Part G, the rank rule `rk` and the admitted lists of constants (`Item3`) -/
structure OnD [FHGR.U.Item3] (D : Local) (rk : RankRule) (M : Model) : Prop where
  /-- GLUE: `D.τ > 0` -/
  tau : 0 < D.τ
  /-- GLUE: the rates, the gap and the exact traces of `M` are those of `D` -/
  tie : Tie D M
  /-- the 33 assumptions of Part G -/
  core : FHGR.U.CoreU (pull rk) M
  /-- RESULT (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` (item 5 of 0.8) -/
  eps2 : Eps2N (pull rk) M
  /-- STANDARD: a convex pressure has a subgradient -/
  sub : SubN M
  /-- RESULT: Lemma H.3, (G5), particle-hole symmetry: gives the constants `C_s, p_*` of (D1) -/
  near : ∃ gX C K em, 0 < em ∧ PureNear M gX C K em
  /-- RESULT (l. 3118 ff.): Theorem D.4 -/
  d4 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ s₀ t, D4all M F t s₀
  /-- RESULT: H.14, H.19, H.22(b) for the tori of Part G. The constants of Part H are microscopic -/
  partH : Tie D M → ∃ h : HC, PartHat (pull rk) M h
  /-- RESULT (l. 2167): Theorem H.1 with its hypotheses G.10, C.11 -/
  h1 : Tie D M → H1hypU (pull rk) D M
  /-- RESULT (l. 2587): Theorem H.21, given H.1 on the same window of slopes -/
  h21 : Tie D M → ∀ CT c Cβ, 0 < c → c < Cβ → ∃ Ctr, 0 ≤ Ctr ∧ ∀ μs > 0, ∀ ε1 > 0, ∀ L1, H_1 D CT μs ε1 c Cβ L1 → ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3
  /-- Part D (8 fields of `DIn`; the last one lists the named statements of `Asm14R`, `Asm17`, `Asm19`, `Asm20`), for `ε₂^*` below a bound that depends on `h` only:
  constants, palette and `C_p` exist. PROVED from it (FH.U_D3): D.17, D.19, D.20 along the sequences of J.3 -/
  partD : ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0,
    ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), DIn rk M h e2s F Cs ps dc Pal Cp
  /-- GLUE: the ranks of the crossing edges are distinct and lie in `1..M_s` (B.D3) -/
  rkok : FH.RankOk rk
  /-- STANDARD: measurability of the rank rule in the times -/
  meas : FH.U.MeasOk rk
  /-- RESULT (l. 673): Lemma B.3(1)-(3) for one cut -/
  wf : FH.RankOk rk → FH.U.Need_WF rk
  /-- RESULT: Lemma B.3 (caps near the wall) -/
  caps : FH.RankOk rk → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Need_CapsNear rk (XF F Cs ps)
  /-- RESULT: Lemma B.12 -/
  b12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Need_B_12 (XF F Cs ps)
  /-- RESULT: Theorem B.13 -/
  b13 : FH.RankOk rk → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Need_B_13 rk (XF F Cs ps)
  /-- RESULT (l. 3587): the frame of Lemma F.1 in the screened range; the frame is a near-cube with the constant `4𝖡+4b₀ ≤ k₀` of D.14 -/
  f1 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Core_F1_frame (4 * (F.X.P₀.B : ℝ) + 4 * b₀) rk (XF F Cs ps)
  /-- RESULT: Lemma F.6 -/
  f6 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.F_6 rk (XF F Cs ps)
  /-- RESULT: Lemma F.12 -/
  f12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.F_12v rk (XF F Cs ps)
  /-- RESULT: Lemma F.17, first claim -/
  f17 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.F_17av rk (XF F Cs ps)
  /-- RESULT: the cut and the frame estimate in the proof of Theorem F.20; `A` is absolute -/
  f20 : ∃ A > 0, A ≤ 10 ^ 6 ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, FH.U.Core_F20_cut rk (XF F Cs ps) A
  /-- RESULT (l. 3887 ff.): Theorem F.22, ranges III, IV, for `η₀` below a bound that depends on the ellipticity only -/
  f22 : ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → F.X.η₀ ≤ η → ∀ Cs > 0, ∀ ps > 0, ∀ kmax, FH.U.Core_F22 rk (XF F Cs ps) kmax cq Cq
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
  onD : ∀ D : Local, D.Good → ∃ (_ : FHGR.U.Item3) (rk : RankRule) (M : Model), OnD D rk M

theorem left_of (a : Assumed) {D : Local} [FHGR.U.Item3] {rk : RankRule} {M : Model} (o : OnD D rk M) :
    ∃ CT c Cβ, 0 ≤ CT ∧ 0 < c ∧ ∃ Ctr εH, 0 ≤ Ctr ∧ 0 < εH ∧ HInput D CT Ctr c Cβ εH := by
  have hM := o.core.ok
  obtain ⟨CT, hCT, h1⟩ := o.h1 o.tie
  obtain ⟨Ctr, hCtr, h21⟩ := o.h21 o.tie CT 1 2 one_pos (by norm_num)
  refine ⟨CT, 1, 2, hCT.le, one_pos, ?_⟩
  suffices ∃ εH > 0, HInput D CT Ctr 1 2 εH by obtain ⟨e, h, H⟩ := this; exact ⟨Ctr, e, hCtr, h, H⟩
  -- microscopic constants
  obtain ⟨h, pH⟩ := o.partH o.tie
  obtain ⟨-, g9, g10, c11, c11t, -, -, -, gG⟩ := FHGR.U.partGU (pull rk) M o.core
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
      FH.U.Core_F1_frame kf rk X → FH.U.F_1a rk X kmax cq Cq C := fun σ => by
    by_cases hs : 0 < σ ∧ σ < 1
    · obtain ⟨C, -, H⟩ := FH.U.F_1a_cite (rk := rk) (Cq := Cq) hcq (FHE.F_E_13 a.sob e13 hs.1 hs.2) e151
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
  have f1b : ∀ k, kmin ≤ k → FH.U.F_1b rk (XF F Cs ps) k cq Cq := fun k hk => FH.U.F_1b_cite hX hk e151 b12 hfr
  have f17c := FH.U.F_17c_cite hX o.meas b8 (o.wf o.rkok) f17 (FH.U.F_17b_cite hX o.meas b8 f12)
  have t20 : F_20t rk (XF F Cs ps) (1 - A * F.X.d) := FH.U.F_20_cite hX hA hd1 hd2 hd3 f17c (f20 F aF hτ Cs hCs ps hps)
  have t22 : ∀ k, kmin ≤ k → F_22t rk (XF F Cs ps) k cq Cq := fun k hk => FH.U.F_22_cite hX o.meas b8 (o.wf o.rkok) (o.caps o.rkok F aF hτ Cs hCs ps hps) (o.b13 o.rkok F aF hτ Cs hCs ps hps) (f1b k hk)
    (o.f6 F aF hτ Cs hCs ps hps) f12 f17 (f22 F aF hτ hη0 Cs hCs ps hps k)
  have hdp : 0 < F.X.d := hF.x.dd.1
  obtain ⟨tH, h1⟩ := h1 F aF hτ
  exact HInput_all hM hCs hps st'
    (fun F aF hτ => (FH.U.F_19_all (XF_ok aF.ok hCs hps) o.meas (FH.U.B_8_proof rk _ (XF_ok aF.ok hCs hps)) (o.wf o.rkok) (o.f12 F aF hτ Cs hCs ps hps) (o.f17 F aF hτ Cs hCs ps hps)).2)
    c11 c11t o.eps2 o.sub g9 g10 pH he2 (g17c_mono hee (g17c_of g17)) (g20c_mono hee (g20c_of g20)) (dens_mono hee hd) hF aF hτ hC1 hC1.ge ⟨t4, h4⟩ (v := 1 - A * F.X.d) (by linarith) (by nlinarith)
    (fun k hk => F_1t_of (f1a k kmin (kb k hk) hk _ hX rfl b12 hfr) hCad) t20 t22 (dnamed_of hM o.eps2 he2 hCs hps st' hF aF hτ ⟨t4, h4⟩ hDI) o.tau one_pos (by norm_num) ⟨tH, fun q => h1 q 1 2 one_pos⟩ h21

/-- **THEOREM 0.1** (the concrete statement) from `Assumed` -/
theorem Theorem_0_1_of_assumed (a : Assumed) : FH.A.Theorem_0_1 := by
  refine Theorem_0_1_of a.a1 fun D hD => ?_
  obtain ⟨i, rk, M, o⟩ := a.onD D hD
  obtain ⟨CT, c, Cβ, hCT, hc, Ctr, εH, hCtr, hε, hH⟩ := left_of a o
  obtain ⟨C1, ε1, hC1, hε1, i1⟩ := FH.HX.I_1_proof hD
  obtain ⟨C3, ε3, hC3, hε3, h3⟩ := I_3_proof hD hC1 hCtr hε1 i1 (I_6a_of FH.HX.I_6_proof)
  obtain ⟨C0, hC0, i14⟩ := FH.HX13.I_14_proof hD
  exact I_16_of' hD hc hCT hCtr ⟨hε, hε1, hε3, hε3, lt_min hε3 one_pos⟩ ⟨hC1, hC3, by positivity, by positivity⟩ hH i1 (I_2_proof hD) h3
    (I_11_of FH.HX.I_7_proof FH.HX.I_8_proof FH.HX.I_9_proof) (I_12_of FH.HX.I_7_proof FH.HX.I_8_proof FH.HX.I_10_proof) (FH.HX13.I_13_proof hD hC3 h3) (i14 hC3 h3) a.i15
end FH.T.U
#print axioms FH.T.U.Theorem_0_1_of_assumed
