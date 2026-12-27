/-
FH.R5_All: **Theorem 0.1 from the corrected list of the fifth repair.** Text: the working text.md.  Against FH.R4_Red:
the prefix is the definite `prefB` (output of the stages of Part C on the path model `pmB`), not a free object; Proposition C.10 is PROVED (`FH.R5.C_10_5`, `c10_B5`; the old statement `FH.C.C_10` is false: `FH.S3.not_C_10`), so are H.15 for the pure model, G.5, G.6, G.12 (FH.HX_U*), and the Jensen step from the
measurability `MsyB`; the class of constants is `item3 T` of FH.R5_Item3 (`C4 ≥ C'` of Theorem D.4, `c_P` a multiple of `b₀`); `cmp7`, `f22` corrected in their definitions (FH.X_G7, FH.X_F1); the graphs have the source rule of the text. No axioms, no `sorry`.
-/
import FH.R5_Out
import FH.R5_Item3
import FH.PB_All
import FH.PB_A7
import FH.HX_UA
import FH.HX_UK
import FH.HX_UN
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R5
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)
open FH.PB (prefB prefB_zero CanB LCbr SymT prefS_of sbas_exists)

/-- NAMED: C.11(c) at the fields and rates of Lemma G.13: `prefB` is measurable in the times. (The other clause of `FH.HX.U.PrefSy`, stage 0 is empty, is proved) -/
def MsyB [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ (d : ℕ), d0 ≤ d → InI (modelP0 D) F q d μ → ∀ (g : ℝ) (y : FHG.Fld), G11 F d g →
  y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => (modelP D (prefB D b cst)).pref F q μ (Jd F q d) y g X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m
theorem prefSy_of [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} (h : MsyB D b cst) : FH.HX.U.PrefSy (modelP D (prefB D b cst)) := fun F hF hτ => by
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun Cy hC => ?_⟩
  obtain ⟨d0, h⟩ := h Cy hC
  exact ⟨d0, fun q hq μ d hd hi g y hg hy => ⟨fun X h' mk => prefB_zero y g X h' mk, h q hq μ d hd hi g y hg hy⟩⟩
/-- not used for Theorem 0.1: the sum (C5) at `U = 0` for the starting family of `prefB` is the exact trace, from the named Lemmas A.6, A.7, (A25), A.10(1) of Part A -/
theorem exact5 {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] (hε : 0 < ε) (hd : 4 ≤ d) {μ κ g : ℝ} (h6 : FH.PB.A6S b ε hor d) (h7 : FH.PB.A7S b ε P hor d J μ g) (h25 : FH.PB.A25S b ε P hor d J κ)
    (h10 : FH.PB.A10S b ε P hor d J κ g) {y : FHG.Fld} (hy : y.hor = hor) : FH.C.Zrep (FH.C.Pot.zero _) (FH.PB.F0B b ε P hor d J κ g) (FH.W.cx y) = ((FH.P.ZexP D ε μ P.ν d J y g : ℝ) : ℂ) := FH.PB.exact_of b ε P hor d J hD hε hd h6 h7 h25 h10 hy

/-- what is assumed about one good plaquette `D`: for the definite prefix `prefB D b cst` (`b` = site basis of A.4, `cst` = constants of C.4). Against FH.R4_Red: `cstB, inpB, canB, lcb, sym, msy` in place of `out, pfx, jen`; no `g5, g6, eig` (PROVED: FH.HX_UJ, FH.HX_UK) -/
structure OnD [FHGR.U.Item3] (T : Tl) (Cf : ℝ → ℝ) (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  /-- GLUE (definition): `rk₀` is the rank rule of B.D3, for the grain `b₀`. Exists: `FH.BR.rank_exists_loc` -/
  rkB : FH.B.RankOk FH.b₀ rk₀
  /-- GLUE (definition): it reads the crossing edges of the cube only (B.D3: "and only these") -/
  rkL : FH.BR.RankLoc rk₀
  /-- GLUE (definition): the constants of C.4 -/
  cstB : ∃ t, CstB5 Cf D cst t
  /-- RESULT: C.1, C.2 for the path model `pmB` (`Mod2`; new: `RestB` = locality of the interior integrals, measurability in the marks) and Input C.0 for `F_0` (`In5`). NOT asked: that the sum (C5) is the exact trace (`exact5`: it follows from A.6, A.7, (A25), A.10(1); the proof of Theorem 0.1 does not use it) -/
  inpB : ∃ C₅ Cr t, InpB5 D b cst C₅ Cr t
  /-- RESULT: C.11(d) -/
  canB : ∃ t, CanB D b cst t
  /-- GLUE: (LC) of Part G gives (LC) of the path model (Lemma B.2) -/
  lcb : ∃ t, LCbr D b cst (pull (FH.W.rkF rk₀)) t
  /-- RESULT C.11(c): symmetries, measurability, connected supports -/
  sym : SymT D b cst
  /-- RESULT: Theorem B.10(2) at rate 0 -/
  b10 : FHGR.U.W.B10T (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: Theorem B.13, Lemma B.12 for the actual kernels (Lemma G.7, range 1); NEW in `scr7`, `cmp7`, `term7`: `m ∈ ∂p_∞(μ)`. NOT joined to `B_12R`, `B_13R`: skew factor, field `y`, prefix at `(y,g)` -/
  scr7 : FHGR.U.X.Scr7 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: Lemma G.7, range 2. R5: only for `CK ≥ (1/c_*)^{1/ξ₁}` -/
  cmp7 : FHGR.U.X.Cmp7 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: Lemma G.7, terminal sides -/
  term7 : FHGR.U.X.Term7 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: the clearing of Theorem B.10 at rate `g` -/
  clear : ClearS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: flag and edge step of G.9(a) -/
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: C.11(e), C.12(d) -/
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: C.13, C.12(b) -/
  pin : PinOffS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: steps 1-3 of Theorem G.10; NEW: (A1) for the prefix at `L` -/
  rules : FHGR.U.X.Rules10 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT C.11(c) at the fields and rates of Lemma G.13: measurability in the times (weaker than `Jen13`, which follows with the other fields: `FH.HX.U.jen_field`) -/
  msy : MsyB D b cst
  /-- result: Lemma B.8 with (B28) (Lemma G.15) -/
  expM : FHGR.U.ExpM (modelP D (prefB D b cst))
  /-- result: the construction of Theorem G.16 up to (G33); NEW: (A1) for the prefixes at `D` and `d` -/
  shell : FHGR.U.X.Shell16 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: Lemma B.7(2) around the inner cube -/
  cut27 : FHGR.U.Cut27 (modelP D (prefB D b cst))
  /-- result: Lemma F.4 for one box, one field, under S-prior(`D`) (CORRECTED, FH.Y_GCite) -/
  f4b : FHGR.U.Y.F4b (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: Lemma B.7 for a division into boxes -/
  cutN : FHGR.U.CutN (modelP D (prefB D b cst))
  /-- result: Lemma B.7 for a torus cut into boxes -/
  cutT : FHGR.U.CutT (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: Lemma F.4 with pins at rate `≤ e^{-R^{κ₁}}`; `C₃` fixed by `C₁` -/
  f4u : FHGR.U.F4uC (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` (item 5 of 0.8) -/
  eps2 : Eps2N (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT (l. 3139): Theorem D.4. R5: the class has `C4 ≥ C'`, `C' = T.C4t` reads the constants before `d`, `K` only -/
  d4 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∃ s₀ t, D4all (modelP D (prefB D b cst)) F t s₀
  /-- RESULT (l. 2167): Theorem H.1 with its hypotheses G.10, C.11 -/
  h1 : H1hypU (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst))
  /-- RESULT (l. 2416): Theorem H.14, `N ≤ β ≤ N⁴`, with (J1), G.10, C.11 at the slope (, l. 2162) -/
  h14 : H14x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst))
  /-- RESULT (l. 2438): Proposition H.15, `N ≤ β ≤ N⁴`, with the same hypotheses; `K` after `C_T1` -/
  h15 : H15x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst))
  /-- RESULT (l. 2483): Theorem H.16, both ranges, with the same hypotheses. H.14 to H.16 give `PartHat` (FH.HX_SF) and H.21 (FH.X_HG) -/
  h16 : H16x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst))
  /-- Part D, CORRECTED (8 fields of `DIn` of FH.X_D3, `meas` removed; the last one lists the 11+5+3+2 named statements of `Asm14R`, `Asm17`, `Asm19`, `Asm20` of FH.Y_PartD), for `ε₂^*` below a bound that depends on `h` only:
  constants, palette and `C_p` exist. R4: with `Fit T F dc` (`h_*` before `h₀`, `𝖡`; compatible with the class: `FH.R5.d1_of`). PROVED from it (FH.U_D3): D.17, D.19, D.20 along the sequences of J.3 -/
  partD : ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps →
    ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), Fit T F dc ∧ FH.T.U.X.DIn (FH.W.rkF rk₀) (modelP D (prefB D b cst)) h e2s F Cs ps dc Pal Cp
  /-- STANDARD: measurability of the rank rule in the times -/
  meas : FH.U.MeasOk (FH.W.rkF rk₀)
  /-- RESULT: Lemma B.12; CORRECTED: `ε₀ ≤ 1`, and in all fields with `Cs, ps`: these are constants of (D1) for `M` (`StdAt`) -/
  b12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.X.Need_B_12 (XF F Cs ps)
  /-- RESULT: Theorem B.13; CORRECTED: `ν` in its window -/
  b13 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.X.B13F (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT (l. 3587): the frame of Lemma F.1 in the screened range, `D_f` above a threshold (CORRECTED); the frame is a near-cube with the constant `4𝖡+4b₀ ≤ k₀` of D.14 -/
  f1 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.Y.Core_F1_frame (4 * (F.X.P₀.B : ℝ) + 4 * b₀) (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.6; CORRECTED: given Lemma F.1 at `D` -/
  f6 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.X.F_6 (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.12 -/
  f12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.F_12v (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: Lemma F.17, first claim -/
  f17 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.F_17av (FH.W.rkF rk₀) (XF F Cs ps)
  /-- RESULT: the cut and the frame estimate in the proof of Theorem F.20. R3 (0.8 item 3, l. 3872 , (J3) l. 3972): the frame is priced with `max(C₁, C_bare)`; the constant `C_σ` of the
  term `C_σ(1+C₂)d^σ D^{2+σ}` may depend on `σ`; `A` (the `C` of `Cd`) is absolute; `Cb = C_bare` does not depend on the exponents -/
  f20 : ∃ A > 0, ∃ Af > 0, ∃ Cb ≥ 0, ∃ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps →
    FH.U.R3.Core_F20_cut (FH.W.rkF rk₀) (XF F Cs ps) A Af Cb (Cσ F.X.P₀.σ)
  /-- RESULT (l. 3887 ff.): Theorem F.22, ranges III, IV, for `η₀` below a bound that depends on the ellipticity only. R3: `K` above a threshold that depends on the constants fixed before `K`
  ("For `K` large", trace test, l. 3884, l. 3909; 0.8 item 3); near-cubes with `kmax ≥ 4𝖡+4b₀` only (the class of D.14, D.17). R5: D.17, D.19, D.20 are given along every subsequence -/
  f22 : ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∃ Kt : FHG.Fixd → ℝ, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → F.X.η₀ ≤ η → Kt (FH.T.U.R3G.preK F.X) ≤ F.X.P₀.K → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps →
    ∀ kmax, 4 * (F.X.P₀.B : ℝ) + 4 * b₀ ≤ kmax → FH.U.X.Core_F22 (FH.W.rkF rk₀) (XF F Cs ps) kmax cq Cq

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
  /-- the record of each good plaquette, for the site basis `b` given by `sbas_exists`; free: the constants `T` of the class (with `C'` of Theorem D.4), the rank rule, the constants `cst` of C.4. `Cf` = the constant of Proposition C.10 as a function of `C_v` (PROVED to exist: `c10_B5`) -/
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ (rk₀ : FH.B.RankRule) (cst : CstF), @OnD (item3 T) T Cf D rk₀ (sbas_exists hD).some cst

theorem gen_of {D : Local} (hD : D.Good) {T : Tl} (hT : T.Ok) {Cf : ℝ → ℝ} {b : SBas D} {cst : CstF} {rk₀ : FH.B.RankRule}
    (hC : ∀ [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {C₅ Cr : Fix3 → ℝ} {t1 t2 t3 t4 : Fix3 → Thr}, CstB5 Cf D cst t1 → InpB5 D b cst C₅ Cr t2 → CanB D b cst t3 → LCbr D b cst rk t4 → C10T rk (modelP D (prefB D b cst)))
    (o : @OnD (item3 T) T Cf D rk₀ b cst) : @FH.T.U.R3G.OnD (item3 T) D rk₀ (modelP D (prefB D b cst)) 0 := by
  letI := item3 T
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := modelP_fields hD (prefB D b cst)
  have g1 := FH.HX.Pm.G_1_modelP hD (prefB D b cst)
  obtain ⟨q1, q2⟩ := modelP_cond hD (prefB D b cst) g1 FH.HX.Pm.G_4_proof
  obtain ⟨t1, h1⟩ := o.cstB
  obtain ⟨C₅, Cr, t2, h2⟩ := o.inpB
  obtain ⟨t3, h3⟩ := o.canB
  obtain ⟨t4, h4⟩ := o.lcb
  have bc : PartBC rk₀ (modelP D (prefB D b cst)) := ⟨o.rkB, o.rkL, hC h1 h2 h3 h4, prefS_of o.sym, o.b10⟩
  have g9 : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) :=
    { ok := p1, pbd := q1, id19 := p3, g1 := q2, scr7 := o.scr7, cmp7 := o.cmp7, term7 := o.term7, clear := o.clear, top := o.top, trace := o.trace, pin := o.pin }
  exact { ca := le_rfl
          tie := p2
          bc := bc
          g9 := g9
          core := { facts := FHGR.U.R3.facts_of hD (FH.R4.evenP _ _), trans := p4, meas := p6, holZ := p7, cvxT := p8, g5 := FH.HX.U.G_5_modelP hD _, g6 := FH.HX.U.G_6_modelP hD _, rules := o.rules, g12 := FH.HX.U.G_12_modelP hD _, jen := FH.HX.U.jen_field hD bc g9 (prefSy_of o.msy), expM := o.expM, shell := o.shell, cut27 := o.cut27, f4b := o.f4b, cutN := o.cutN, cutT := o.cutT, f4u := o.f4u }
          eps2 := o.eps2, g1 := g1, d4 := o.d4, h1 := o.h1, h14 := o.h14, h15 := o.h15, h16 := o.h16, partD := fun h => by
            obtain ⟨e, he, H⟩ := o.partD h
            exact ⟨e, he, fun e2s h1 h2 F hF hτ Cs hs ps hp hSt => by
              obtain ⟨dc, Pal, Cp, -, k⟩ := H e2s h1 h2 F hF hτ Cs hs ps hp hSt
              exact ⟨dc, Pal, Cp, k⟩⟩
          meas := o.meas, b12 := o.b12, b13 := o.b13, f1 := o.f1, f6 := o.f6, f12 := o.f12, f17 := o.f17, f20 := o.f20, f22 := o.f22, exF := exF_T hT hD.τpos }

/-- **THEOREM 0.1** (the concrete statement) from the corrected list -/
theorem Theorem_0_1_of_assumed (a : Assumed) : FH.A.Theorem_0_1 := by
  obtain ⟨Cf, hC⟩ := c10_B5
  exact FH.T.U.R3G.Theorem_0_1_of_assumed ⟨a.sob, a.e11, a.e12, a.e15, FH.HX.Pm.G_4_proof, FH.HX.U.h15p_proof, fun D hD => by
    obtain ⟨T, hT, rk₀, cst, o⟩ := a.onD Cf D hD
    exact ⟨item3 T, rk₀, modelP D (prefB D _ cst), 0, gen_of hD hT (fun h1 h2 h3 h4 => hC h1 h2 h3 h4) o⟩⟩
#print axioms Theorem_0_1_of_assumed
end FH.R5
