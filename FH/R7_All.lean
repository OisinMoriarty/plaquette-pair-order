/-
FH.R7_All: **Theorem 0.1 from the list of the seventh repair.** Text: the working text.md (line numbers in the field comments: v24). Against FH.R6_All (path model `pmC`, no `inpB`):
(1) test 3 of B.D7 has the order of the caps (`FH.CapOrd`, Lemma B.4) in `Admitted`, `Adm`, `ClassA`, `RootTests`, `SPrAll`, `LowerCase`; records of histories have it (FH.R7_Hist) and it is kept by the symmetries (FH.R7_Ord);
(2) the field `d4` (Theorem D.4) is GONE: it is PROVED (`FH.R7.d4_proof`), with the absolute constant 300 (`Tl.Ok.C4`);
(3) the graphs of Parts F, G know the history of their ends (B.3(1), `Hist`);
(4) states of Part D have a potential without term of empty support and with connected supports (`StateOk.supp`; without it D.7(2) is false, `FH.QE.not_D7c`); (D1) with `C = 6`, lateral counts as in Lemma D.13.4 (`InhPorts.cnt`); palettes with enough slots;
(5) GONE because PROVED: `sob, e11, e12, e15, expM, cut27, cutN, cutT` (HX_W*), `rkB, rkL, meas` (the rank rule is `FH.K.rkK b₀`), D.15, `Asm19`, D.18, `Core_split8R`, the constants of Part D (K_*, Q_*). D.12 (`FH.KG.d12E`). `h15` is proved, `h1, h14, h16` are reduced to `H1p`, `S14x`, `H13x` (`partH_modelP`; cutoff function: `prof_ok`). No axioms, no `sorry`.
-/
import FH.R6_All
import FH.HX_XZA
import FH.R7_D4d
import FH.R7_Hist
import FH.R7_Prof
import FH.K_Cst
import FH.K_Meas
import FH.HX_WC
import FH.HX_WG
import FH.HX_WI
import FH.HX_WR
import FH.HX_WZD
import FH.HX_WZN
import FH.HX_WZT
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R7
open FH.R5 (Tl item3 Fit Itm exF_T)
open FH.R6 (prefB SymT prefS_of CstB6 CanB6 LCbr6 MsyB prefSy_of KerJ AdmJ c10_B6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)
open FH.PB (sbas_exists)

/-- such a palette exists for every grain -/
theorem pal_ex {B : ℕ} (hB : 0 < B) : ∃ Pal : Palette, Pal.Fits B ∧ 2 * (B ^ 2 + 16) ≤ Pal.N := by
  set N := 2 * (B ^ 2 + 16)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨FH.DR.mkPal N (B / (2 * (1 + 2 * N))) (by positivity), ?_, le_rfl⟩
  show (B : ℝ) / (2 * (1 + 2 * N)) + 2 * (B / (2 * (1 + 2 * N))) * N ≤ B / 2
  apply le_of_eq; field_simp
/-- what is assumed about one good plaquette `D`: for the definite prefix `prefB D b cst` (`b` = site basis of A.4, `cst` = constants of C.4). No `d4` (Theorem D.4 is PROVED: `d4_proof`). Against FH.R4_Red: `cstB, canB, lcb, sym, msy` in place of `out, pfx, jen`; no `g5, g6, eig` (PROVED: FH.HX_UJ, FH.HX_UK) -/
structure OnD7 [FHGR.U.Item3] (T : Tl) (Cf : ℝ → ℝ) (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  /-- GLUE (definition): the constants of C.4; exist: `cstB6_ex` -/
  cstB : ∃ t, CstB6 Cf D cst t
  /-- RESULT: C.11(d) -/
  canB : ∃ t, CanB6 D b cst t
  /-- GLUE: (LC) of Part G gives (LC) of the path model (Lemma B.2) -/
  lcb : ∃ t, LCbr6 D b cst (pull (FH.W.rkF rk₀)) t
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
  /-- result: the construction of Theorem G.16 up to (G33); NEW: (A1) for the prefixes at `D` and `d` -/
  shell : FHGR.U.X.Shell16 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: Lemma F.4 for one box, one field, under S-prior(`D`) (CORRECTED, FH.Y_GCite) -/
  f4b : FHGR.U.Y.F4b (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: Lemma F.4 with pins at rate `≤ e^{-R^{κ₁}}`; `C₃` fixed by `C₁` -/
  f4u : FHGR.U.F4uC (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` (item 5 of 0.8) -/
  eps2 : Eps2N (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT (l. 2167): what is left of Theorem H.1 (sign `+h_N`); gives `h1` (`FH.HX.Pe.partH_modelP`) -/
  h1p : FH.HX.Pe.H1p (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst))
  /-- RESULT (l. 2416): what is left of Theorem H.14 -/
  s14 : FH.HX.Pe.S14x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst))
  /-- RESULT: Theorem H.13, for the definite cutoff function `prof` (FH.R7_Prof); gives, with `h1p`, Theorem H.16. H.15 is PROVED -/
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) prof
  /-- Part D, what is left of it (`FH.K.PartK`, FH.K_Cst): the constants are explicit (`dcK`); PROVED and absent: `c_P`, D.15, `Core_split8R` (`FH.QG.core_split8Q`), all of `Asm19`, D.18; `cell`, `d16` are reduced to `Rec_13`, `J16`. R7: states have `Supp Φ`; the palette fits the grain
  and has at least `2(𝖡²+16)` slots (`pal_ex`; without slots `Core_fill14` is false, `FH.QV.not_fill14_N0`). For `ε₂^*` below a bound that depends on `h` only -/
  partD : FH.K.PartK T (modelP D (prefB D b cst)) (FH.W.rkF rk₀) D.τ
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
structure Assumed7 : Prop where
  /-- STANDARD (measurability): the kernels of `pmC` in cube, marks and record together -/
  kerJ : KerJ
  /-- STANDARD (measurability): admission in cube, history and marks together -/
  admJ : AdmJ
  /-- the record of each good plaquette, for the site basis `b` given by `sbas_exists`; free: the constants `T` of the class (with `C4t ≥ 300`, the constant of Theorem D.4), the rank rule, the constants `cst` of C.4. `Cf` = the constant of Proposition C.10 as a function of `C_v` (PROVED to exist: `c10_B6`) -/
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF, @OnD7 (item3 T) T Cf D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst

theorem gen_of7 {D : Local} (hD : D.Good) {T : Tl} (hT : T.Ok) {Cf : ℝ → ℝ} {b : SBas D} {cst : CstF} {rk₀ : FH.B.RankRule} (hr : FH.B.RankOk FH.b₀ rk₀ ∧ FH.BR.RankLoc rk₀ ∧ FH.U.MeasOk (FH.W.rkF rk₀))
    (hK : KerJ) (hA : AdmJ) (hC : ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr}, CstB6 Cf D cst t1 → KerJ → AdmJ → CanB6 D b cst t3 → LCbr6 D b cst rk t4 → C10T rk (modelP D (prefB D b cst)))
    (o : @OnD7 (item3 T) T Cf D rk₀ b cst) : @FH.T.U.R3G.OnD (item3 T) D rk₀ (modelP D (prefB D b cst)) 0 := by
  letI := item3 T
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := modelP_fields hD (prefB D b cst)
  have g1 := FH.HX.Pm.G_1_modelP hD (prefB D b cst)
  obtain ⟨q1, q2⟩ := modelP_cond hD (prefB D b cst) g1 FH.HX.Pm.G_4_proof
  obtain ⟨H1, H14, H15, H16⟩ := FH.HX.Pe.partH_modelP hD (pull (FH.W.rkF rk₀)) (prefB D b cst) prof_ok o.h1p o.s14 o.h13
  obtain ⟨t1, h1⟩ := o.cstB
  obtain ⟨t3, h3⟩ := o.canB
  obtain ⟨t4, h4⟩ := o.lcb
  have bc : PartBC rk₀ (modelP D (prefB D b cst)) := ⟨hr.1, hr.2.1, hC hD h1 hK hA h3 h4, prefS_of o.sym, o.b10⟩
  have g9 : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) :=
    { ok := p1, pbd := q1, id19 := p3, g1 := q2, scr7 := o.scr7, cmp7 := o.cmp7, term7 := o.term7, clear := o.clear, top := o.top, trace := o.trace, pin := o.pin }
  exact { ca := le_rfl
          tie := p2
          bc := bc
          g9 := g9
          core := { facts := FHGR.U.R3.facts_of hD (FH.R4.evenP _ _), trans := p4, meas := p6, holZ := p7, cvxT := p8, g5 := FH.HX.U.G_5_modelP hD _, g6 := FH.HX.U.G_6_modelP hD _, rules := o.rules, g12 := FH.HX.U.G_12_modelP hD _, jen := FH.HX.U.jen_field hD bc g9 (prefSy_of o.msy), expM := FH.HX.Ex.expM_proof hD _, shell := o.shell, cut27 := FH.HX.Cu.cut27_all _, f4b := o.f4b, cutN := FH.HX.Cu.cutN_all _, cutT := FH.HX.Cu.cutT_modelP hD bc, f4u := o.f4u }
          eps2 := o.eps2, g1 := g1, d4 := d4_proof hD hT _, h1 := H1, h14 := H14, h15 := H15, h16 := H16, partD := fun h => by
            obtain ⟨e, he, H⟩ := FH.K.partD_of hT o.partD h
            exact ⟨e, he, fun e2s h1 h2 F hF hτ Cs hs ps hp hSt => by
              obtain ⟨dc, Pal, Cp, -, k⟩ := H e2s h1 h2 F hF hτ Cs hs ps hp hSt
              exact ⟨dc, Pal, Cp, k⟩⟩
          meas := hr.2.2, b12 := o.b12, b13 := o.b13, f1 := o.f1, f6 := o.f6, f12 := o.f12, f17 := o.f17, f20 := o.f20, f22 := o.f22, exF := exF_T hT hD.τpos }

/-- **THEOREM 0.1** (the concrete statement) from the corrected list -/
theorem Theorem_0_1_of_assumed7 (a : Assumed7) : FH.A.Theorem_0_1 := by
  obtain ⟨Cf, hC⟩ := c10_B6
  exact FH.T.U.R3G.Theorem_0_1_of_assumed ⟨FHE.Sob_proof, FHE.E_11_proof, FHE.E_12_proof, FHE.E_15_3_proof, FH.HX.Pm.G_4_proof, FH.HX.U.h15p_proof, fun D hD => by
    obtain ⟨T, hT, cst, o⟩ := a.onD Cf D hD
    exact ⟨item3 T, FH.K.rkK FH.b₀, modelP D (prefB D _ cst), 0, gen_of7 hD hT ⟨FH.K.rkK_ok _, FH.K.rkK_loc _, FH.K.measOk_of (FH.K.rkK_M _)⟩ a.kerJ a.admJ (fun {_ D} hD {b cst rk t1 t3 t4} h1 hK hA h3 h4 => hC hD h1 hK hA h3 h4) o⟩⟩
#print axioms Theorem_0_1_of_assumed7
end FH.R7
