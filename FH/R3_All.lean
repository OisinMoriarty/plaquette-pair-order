/-
FH.R3_All: **Theorem 0.1 from the list `Assumed` of the third repair (namespace `FH.T.U.R3`), stated for the DEFINITE model `FH.P.modelP D pref`.** Text: the working text.md.  The only free datum of the model is the prefix `pref`; `PrefOut` (FH.R3_Out, with `FH.P.OutP`) is the condition on it.
Proved for `modelP D pref` and so not in the list: `Ok`, `TieS`, `Id19`, `Trans13`, `MeasG`, `HolZ`, `CvxT` (FH.P_All); `Pbd`, `G1per` from `g1`, `g4`; C.10 for the prefix from `c10` and `out`; two of the
three clauses of `Facts`. The derivation is `FH.T.U.R3G` (FH.R3_Gen), for any model. `G_1 (modelP D pref)` is an input. No axioms, no `sorry`.
-/
import FH.R3_Gen
import FH.R3_Out
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U.R3
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P

/-- what is assumed about one good plaquette `D`; `rk₀` = the rank rule of B.D3, `pref` = the output of Part C, `Item3` = the class of admitted lists of constants -/
structure OnD [FHGR.U.Item3] (Cf : ℝ → ℝ) (D : Local) (rk₀ : FH.B.RankRule) (pref : Fix3 → Par → ℝ → ℝ → ℕ → Fld → ℝ → MPot) : Prop where
  /-- GLUE (definition): `rk₀` is the rank rule of B.D3, for the grain `b₀`. Exists: `FH.BR.rank_exists_loc` -/
  rkB : FH.B.RankOk FH.b₀ rk₀
  /-- GLUE (definition): it reads the crossing edges of the cube only (B.D3: "and only these") -/
  rkL : FH.BR.RankLoc rk₀
  /-- GLUE (definition of the prefix): `pref` is the output of Part C for the trace `ZexP D` -/
  out : FHGR.U.R3.PrefOut Cf D (pull (FH.W.rkF rk₀)) pref
  /-- GLUE and RESULT C.11(c): the prefix is empty at stage 0; locality, periods, symmetries, no pins, measurability -/
  pfx : FHGR.U.W.PrefS (modelP D pref)
  /-- RESULT: Theorem B.10(2) at rate 0 -/
  b10 : FHGR.U.W.B10T (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: Theorem B.13, Lemma B.12 for the actual kernels (Lemma G.7, range 1); NEW in `scr7`, `cmp7`, `term7`: `m ∈ ∂p_∞(μ)`. NOT joined to `B_12R`, `B_13R`: skew factor, field `y`, prefix at `(y,g)` -/
  scr7 : FHGR.U.X.Scr7 (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: Lemma G.7, range 2 -/
  cmp7 : FHGR.U.X.Cmp7 (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: Lemma G.7, terminal sides -/
  term7 : FHGR.U.X.Term7 (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: the clearing of Theorem B.10 at rate `g` -/
  clear : ClearS (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: flag and edge step of G.9(a) -/
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: C.11(e), C.12(d) -/
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: C.13, C.12(b) -/
  pin : PinOffS (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result of the text: Lemma G.5 -/
  g5 : FHG.G_5 (modelP D pref)
  /-- result of the text: Lemma G.6 -/
  g6 : FHG.G_6 (modelP D pref)
  /-- RESULT (proof of G.14): `log Z_d^+` is even in the tilt. The other two clauses of `Facts` (pin, convexity) are proved -/
  even : FHGR.U.R3.EvenP (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result: steps 1-3 of Theorem G.10; NEW: (A1) for the prefix at `L` -/
  rules : FHGR.U.X.Rules10 (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result: the eigenvector step of Lemma G.12 -/
  eig : FHGR.Eig12 (modelP D pref)
  /-- result: the Jensen step of Lemma G.13 -/
  jen : FHGR.U.Jen13 (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result: Lemma B.8 with (B28) (Lemma G.15) -/
  expM : FHGR.U.ExpM (modelP D pref)
  /-- result: the construction of Theorem G.16 up to (G33); NEW: (A1) for the prefixes at `D` and `d` -/
  shell : FHGR.U.X.Shell16 (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result: Lemma B.7(2) around the inner cube -/
  cut27 : FHGR.U.Cut27 (modelP D pref)
  /-- result: Lemma F.4 for one box, one field, under S-prior(`D`) (CORRECTED, FH.Y_GCite) -/
  f4b : FHGR.U.Y.F4b (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result: Lemma B.7 for a division into boxes -/
  cutN : FHGR.U.CutN (modelP D pref)
  /-- result: Lemma B.7 for a torus cut into boxes -/
  cutT : FHGR.U.CutT (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- result: Lemma F.4 with pins at rate `≤ e^{-R^{κ₁}}`; `C₃` fixed by `C₁` -/
  f4u : FHGR.U.F4uC (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` (item 5 of 0.8) -/
  eps2 : Eps2N (pull (FH.W.rkF rk₀)) (modelP D pref)
  /-- RESULT: Lemma G.1. With the tie (proved) and `g4` it gives the subgradients of `p_∞` for small `ε` and the constants of (D1) (FH.HX_SF) -/
  g1 : FHG.G_1 (modelP D pref)
  /-- RESULT (l. 3118 ff.): Theorem D.4 -/
  d4 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∃ s₀ t, D4all (modelP D pref) F t s₀
  /-- RESULT (l. 2167): Theorem H.1 with its hypotheses G.10, C.11 -/
  h1 : H1hypU (pull (FH.W.rkF rk₀)) D (modelP D pref)
  /-- RESULT (l. 2416): Theorem H.14, `N ≤ β ≤ N⁴`, with (J1), G.10, C.11 at the slope (, l. 2162) -/
  h14 : H14x (pull (FH.W.rkF rk₀)) D (modelP D pref)
  /-- RESULT (l. 2438): Proposition H.15, `N ≤ β ≤ N⁴`, with the same hypotheses; `K` after `C_T1` -/
  h15 : H15x (pull (FH.W.rkF rk₀)) D (modelP D pref)
  /-- RESULT (l. 2483): Theorem H.16, both ranges, with the same hypotheses. H.14 to H.16 give `PartHat` (FH.HX_SF) and H.21 (FH.X_HG) -/
  h16 : H16x (pull (FH.W.rkF rk₀)) D (modelP D pref)
  /-- Part D, CORRECTED (8 fields of `DIn` of FH.X_D3, `meas` removed; the last one lists the 11+5+3+2 named statements of `Asm14R`, `Asm17`, `Asm19`, `Asm20` of FH.Y_PartD), for `ε₂^*` below a bound that depends on `h` only:
  constants, palette and `C_p` exist. PROVED from it (FH.U_D3): D.17, D.19, D.20 along the sequences of J.3 -/
  partD : ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps →
    ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), FH.T.U.X.DIn (FH.W.rkF rk₀) (modelP D pref) h e2s F Cs ps dc Pal Cp
  /-- STANDARD: measurability of the rank rule in the times -/
  meas : FH.U.MeasOk (FH.W.rkF rk₀)
  /-- RESULT: Lemma B.12; CORRECTED: `ε₀ ≤ 1`, and in all fields with `Cs, ps`: these are constants of (D1) for `M` (`StdAt`) -/
  b12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps → FH.U.X.Need_B_12 (XF F Cs ps)
  /-- RESULT: Theorem B.13; CORRECTED: `ν` in its window -/
  b13 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps → FH.U.X.B13F (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT (l. 3587): the frame of Lemma F.1 in the screened range, `D_f` above a threshold (CORRECTED); the frame is a near-cube with the constant `4𝖡+4b₀ ≤ k₀` of D.14 -/
  f1 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps → FH.U.Y.Core_F1_frame (4 * (F.X.P₀.B : ℝ) + 4 * b₀) (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.6; CORRECTED: given Lemma F.1 at `D` -/
  f6 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps → FH.U.X.F_6 (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.12 -/
  f12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps → FH.U.F_12v (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.17, first claim -/
  f17 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps → FH.U.F_17av (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: the cut and the frame estimate in the proof of Theorem F.20. R3 (0.8 item 3, l. 3872 , (J3) l. 3972): the frame is priced with `max(C₁, C_bare)`; the constant `C_σ` of the
  term `C_σ(1+C₂)d^σ D^{2+σ}` may depend on `σ`; `A` (the `C` of `Cd`) is absolute; `Cb = C_bare` does not depend on the exponents -/
  f20 : ∃ A > 0, ∃ Af > 0, ∃ Cb ≥ 0, ∃ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps →
    FH.U.R3.Core_F20_cut (FH.W.rkF rk₀) (XF F Cs ps) A Af Cb (Cσ F.X.P₀.σ)
  /-- RESULT (l. 3887 ff.): Theorem F.22, ranges III, IV, for `η₀` below a bound that depends on the ellipticity only. R3: `K` above a threshold that depends on the constants fixed before `K`
  ("For `K` large", trace test, l. 3884, l. 3909; 0.8 item 3); near-cubes with `kmax ≥ 4𝖡+4b₀` only (the class of D.14, D.17) -/
  f22 : ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∃ Kt : FHG.Fixd → ℝ, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → F.X.η₀ ≤ η → Kt (FH.T.U.R3G.preK F.X) ≤ F.X.P₀.K → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D pref) Cs ps →
    ∀ kmax, 4 * (F.X.P₀.B : ℝ) + 4 * b₀ ≤ kmax → FH.U.X.Core_F22 (FH.W.rkF rk₀) (XF F Cs ps) kmax cq Cq
  /-- GLUE (0.8 item 3): the constants can be chosen in the order `C₁`; `η₀`; exponents; `d`; `K`; `C_adm`. R3: the conditions on `d` are those of the text, `C_σ(1+C₂)d^σ ≤ C₂/4` and
  `C d max(C₁, C_bare) ≤ C₁/4`; `K` above any threshold that reads the constants before it -/
  exF : ∀ C1 A Cb : ℝ, 0 < C1 → 0 < A → 0 ≤ Cb → ∀ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) → ∀ η > 0, ∀ (Kt : FHG.Fixd → ℝ) (Cad : ℝ → ℝ), ∃ F : Fix3, FHGR.U.Adm3 F ∧ F.X.P₀.τ = D.τ ∧ F.X.C₁ = C1 ∧
    F.X.η₀ ≤ η ∧ Kt (FH.T.U.R3G.preK F.X) ≤ F.X.P₀.K ∧ Cad F.X.P₀.σ ≤ F.X.Cadm ∧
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
  /-- RESULT (l. 1194): Proposition C.10 on the abstract path model of Part C; with `out` it gives C.10 for the prefix of Part G -/
  c10 : FH.C.C_10
  /-- RESULT: Lemma G.4, (G5) for the pure model -/
  g4 : FHG.G_4
  /-- RESULT: Proposition H.15 for the pure model -/
  h15p : H15p
  /-- the record of each good plaquette; `Item3`, `rk`, `pref` are chosen before all other constants,
  but after the absolute constants `Cf` of Proposition C.10, which the stages of Part C read -/
  onD : ∀ (Cf : ℝ → ℝ) (D : Local), D.Good → ∃ (_ : FHGR.U.Item3) (rk₀ : FH.B.RankRule) (pref : Fix3 → Par → ℝ → ℝ → ℕ → Fld → ℝ → MPot), OnD Cf D rk₀ pref

/-- the list for `modelP D pref` gives the list for a model -/
theorem gen_of (a : Assumed) {D : Local} (hD : D.Good) [FHGR.U.Item3] {Cf : ℝ → ℝ} (hC : ∀ {D : Local} {rk : FHG.RankRule} {pref}, FHGR.U.R3.PrefOut Cf D rk pref → FHGR.U.W.C10T rk (modelP D pref)) {rk₀ : FH.B.RankRule} {pref} (o : OnD Cf D rk₀ pref) : FH.T.U.R3G.OnD D rk₀ (modelP D pref) 0 := by
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := modelP_fields hD pref
  obtain ⟨q1, q2⟩ := modelP_cond hD pref o.g1 a.g4
  exact { ca := le_rfl
          tie := p2
          bc := ⟨o.rkB, o.rkL, hC o.out, o.pfx, o.b10⟩
          g9 := { ok := p1, pbd := q1, id19 := p3, g1 := q2, scr7 := o.scr7, cmp7 := o.cmp7, term7 := o.term7, clear := o.clear, top := o.top, trace := o.trace, pin := o.pin }
          core := { facts := FHGR.U.R3.facts_of hD o.even, trans := p4, meas := p6, holZ := p7, cvxT := p8, g5 := o.g5, g6 := o.g6, rules := o.rules, g12 := FHGR.G12_of hD.τpos o.g5 o.eig, jen := o.jen, expM := o.expM, shell := o.shell, cut27 := o.cut27, f4b := o.f4b, cutN := o.cutN, cutT := o.cutT, f4u := o.f4u }
          eps2 := o.eps2, g1 := o.g1, d4 := o.d4, h1 := o.h1, h14 := o.h14, h15 := o.h15, h16 := o.h16, partD := o.partD, meas := o.meas, b12 := o.b12, b13 := o.b13, f1 := o.f1, f6 := o.f6, f12 := o.f12, f17 := o.f17, f20 := o.f20, f22 := o.f22, exF := o.exF }

/-- **THEOREM 0.1** (the concrete statement) from `Assumed` -/
theorem Theorem_0_1_of_assumed (a : Assumed) : FH.A.Theorem_0_1 := by
  obtain ⟨Cf, hC⟩ := FHGR.U.R3.c10_of a.c10
  exact FH.T.U.R3G.Theorem_0_1_of_assumed ⟨a.sob, a.e11, a.e12, a.e15, a.g4, a.h15p, fun D hD => by
    obtain ⟨i, rk₀, pref, o⟩ := a.onD Cf D hD
    exact ⟨i, rk₀, modelP D pref, 0, gen_of a hD (fun h => hC h) o⟩⟩

#print axioms gen_of
#print axioms Theorem_0_1_of_assumed
end FH.T.U.R3
