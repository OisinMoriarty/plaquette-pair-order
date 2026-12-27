/-
FH.PB_All: **Theorem 0.1 with a definite prefix.** The list of FH.R4_Red with `pref` replaced by the definite `prefB D b cst` (output of the stages of Part C on the definite path model `pmB`, summed over the fibres), for a site basis `b` of A.4 (exists: `sbas_exists`). The prefix is no longer free:
free are only the constants `cst` of C.4. The field `out` is replaced by the named inputs `CstB, InpB, CanB, LCbr`, the field `pfx` by `SymB` (reversal, reflections, measurability, connected supports; the other clauses of `PrefS` are proved), `C_10` by `C_10K` (class of path models corrected).
`SrcW` is a repair of the encoding, not of the text: the graphs of Part G in the base files allow a source only at units that change the number, the text at any unit; (LC) for the narrow class is asked to give (LC) for the graphs of the text. It disappears when `FHG.GraphOk.src` is replaced by
the rule of the text (`FHGR.U.GraphW`). No axioms, no `sorry`.
WARNING (26 Dec): `C_10K` is refuted in FH/S3_C10.lean (`not_C_10K`; balls about cells are not bounded in the class). Everything here that has `C_10K` as a hypothesis or field (`Theorem_0_1_of_assumed`) is therefore EMPTY until `Geo` is corrected.
-/
import FH.PB_Basis
import FH.R4_Red
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.PB
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)

/-- `PrefOut2` for the class of constants of 0.8 item 3 -/
def PrefOutT (T : FH.R4.Tl) (Cf : ℝ → ℝ) (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (pref : Fix3 → Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot) : Prop := @PrefOut2 (FH.R4.item3 T) Cf D b cst rk pref
/-- NAMED (source rule): (LC) of Part G with the graphs of the base files gives (LC) with the graphs of the text -/
def SrcW [FHGR.U.Item3] (rk : FHG.RankRule) (M : FHG.Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI M F q S μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
  (∀ k ≤ i, FHGR.U.LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, FHGR.U.LC2 rk M F q μ m k g (q.Λ + 1) 1 Clow
/-- C.10 for the prefix, with the graphs of the base files -/
theorem c10T_of [FHGR.U.Item3] {rk : FHG.RankRule} {M : FHG.Model} (h : FHGR.U.C10T2 rk M) (hs : SrcW rk M) : C10T rk M := fun Cl hCl F hF hτ => by
  obtain ⟨a, cs, hc, t, h⟩ := h Cl hCl F hF hτ
  obtain ⟨t', hs⟩ := hs Cl hCl F hF hτ
  exact ⟨a, cs, hc, t.sup t', fun q hq μ m S i g y h1 h2 h3 h4 h5 h6 h7 => h q hq.left μ m S i g y h1 h2 h3 h4 h5 h6 (hs q hq.right μ m S i g h1 h2 h3 h4 h5 h7)⟩
/-- NAMED: the clauses of C.11(c) (l. 1245) not proved for `prefB`: connected supports, reversal, reflections, measurability -/
structure SymB (Φ : FHG.MPot) : Prop where
  rev : ∀ X h m, RevSafe h → Φ (X.image fun z => (z.1, -z.2 - 1)) h.grev (m.map fun p => (p.1, -p.2)) = Φ X h m
  refl : ∀ ax X h m, Φ (X.image fun z => (FHG.reflSite ax z.1, z.2)) (h.grefl ax) (m.map fun p => (FHG.reflSite ax p.1, p.2)) = Φ X h m
  meas : ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m
  conn : ∀ X, ¬ FH.B.Conn X → ∀ h mk, Φ X h mk = 0
lemma prefB_empty {D : Local} {b : SBas D} {cst : CstF} {F q μ m k y g} (h mk) : prefB D b cst F q μ m k y g ∅ h mk = 0 := by
  unfold prefB prefTB
  split_ifs with h1 h2
  · rfl
  · exact absurd h2.1 Finset.not_nonempty_empty
  · rfl
/-- **`Shape` for the prefix**: proved up to `SymB` -/
theorem prefB_shape {D : Local} {b : SBas D} {cst : CstF} {F q μ m k y} (s : SymB (prefB D b cst F q μ m k y 0)) : Shape (prefB D b cst F q μ m k y 0) where
  reads X h h' m1 m2 H Hm := prefB_reads k y 0 X h h' m1 m2 H Hm
  periods a j X h m1 h1 h2 := prefB_periods k y 0 a j X h m1 h1 h2
  rev := s.rev
  refl := s.refl
  nopin X h mk hp := prefB_nopin k y X h mk hp
  meas := s.meas
  empty h mk := prefB_empty h mk
  conn := s.conn
/-- NAMED: `SymB` at zero field and rate, in the range of Part G -/
def SymT [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ (S : ℝ), 1 ≤ S → InI (modelP0 D) F q S μ →
  ∀ J ≤ Jd F q S, SymB (prefB D b cst F q μ (mP D q.ε μ) J FHG.Fld.zero 0)
theorem prefS_of [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} (h : SymT D b cst) : PrefS (modelP D (prefB D b cst)) := fun F hF hτ => by
  obtain ⟨t, h⟩ := h F hF hτ
  exact ⟨t, fun q hq μ S hS hi => ⟨fun X h mk => prefB_zero (m := mP D q.ε μ) FHG.Fld.zero 0 X h mk, fun J hJ => prefB_shape (h q hq μ S hS hi J hJ)⟩⟩

/-- what is assumed about one good plaquette `D`: as `FH.T.U.R4R.OnD`, for the definite prefix `prefB D b cst`. NEW against that list: `cstB, inpB, canB, lcb, srcW, sym` in place of `out, pfx` -/
structure OnD [FHGR.U.Item3] (T : FH.R4.Tl) (Cf : ℝ → ℝ) (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  /-- GLUE (definition): `rk₀` is the rank rule of B.D3, for the grain `b₀`. Exists: `FH.BR.rank_exists_loc` -/
  rkB : FH.B.RankOk FH.b₀ rk₀
  /-- GLUE (definition): it reads the crossing edges of the cube only (B.D3: "and only these") -/
  rkL : FH.BR.RankLoc rk₀
  /-- GLUE (definition): the constants of C.4 -/
  cstB : ∃ t, CstB Cf D cst t
  /-- RESULT: C.1, C.2 for the path model (`Mod2`), Input C.0 for `F_0`, the sum (C5) is the exact trace (A.6, A.7, A.10) -/
  inpB : ∃ C₅ Cr t, InpB D b cst C₅ Cr t
  /-- RESULT: C.11(d) -/
  canB : ∃ t, CanB D b cst t
  /-- GLUE: (LC) of Part G gives (LC) of the path model (Lemma B.2) -/
  lcb : ∃ t, LCbr D b cst (pull (FH.W.rkF rk₀)) t
  /-- ENCODING: source rule -/
  srcW : SrcW (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT C.11(c): symmetries, measurability, connected supports -/
  sym : SymT D b cst
  /-- RESULT: Theorem B.10(2) at rate 0 -/
  b10 : FHGR.U.W.B10T (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: Theorem B.13, Lemma B.12 for the actual kernels (Lemma G.7, range 1); NEW in `scr7`, `cmp7`, `term7`: `m ∈ ∂p_∞(μ)`. NOT joined to `B_12R`, `B_13R`: skew factor, field `y`, prefix at `(y,g)` -/
  scr7 : FHGR.U.X.Scr7 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: Lemma G.7, range 2 -/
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
  /-- result of the text: Lemma G.5 -/
  g5 : FHG.G_5 (modelP D (prefB D b cst))
  /-- result of the text: Lemma G.6 -/
  g6 : FHG.G_6 (modelP D (prefB D b cst))
  /-- result: steps 1-3 of Theorem G.10; NEW: (A1) for the prefix at `L` -/
  rules : FHGR.U.X.Rules10 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- result: the eigenvector step of Lemma G.12 -/
  eig : FHGR.Eig12 (modelP D (prefB D b cst))
  /-- result: the Jensen step of Lemma G.13 -/
  jen : FHGR.U.Jen13 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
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
  /-- RESULT (l. 3118 ff.): Theorem D.4 -/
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
  constants, palette and `C_p` exist. R4: with `Fit T F dc` (`h_*` before `h₀`, `𝖡`; compatible with the class: `FH.R4.d1_of`). PROVED from it (FH.U_D3): D.17, D.19, D.20 along the sequences of J.3 -/
  partD : ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps →
    ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), FH.R4.Fit T F dc ∧ FH.T.U.X.DIn (FH.W.rkF rk₀) (modelP D (prefB D b cst)) h e2s F Cs ps dc Pal Cp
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
  ("For `K` large", trace test, l. 3884, l. 3909; 0.8 item 3); near-cubes with `kmax ≥ 4𝖡+4b₀` only (the class of D.14, D.17) -/
  f22 : ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∃ Kt : FHG.Fixd → ℝ, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → F.X.η₀ ≤ η → Kt (FH.T.U.R3G.preK F.X) ≤ F.X.P₀.K → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps →
    ∀ kmax, 4 * (F.X.P₀.B : ℝ) + 4 * b₀ ≤ kmax → FH.U.X.Core_F22 (FH.W.rkF rk₀) (XF F Cs ps) kmax cq Cq

/-- **All assumptions left** -/
structure Assumed : Prop where
  sob : FHE.Sob
  e11 : FHE.E_11
  e12 : FHE.E_12
  e15 : FHE.E_15_3
  /-- RESULT (l. 1194): Proposition C.10 on the path model of Part C, for the corrected class of models -/
  c10 : C_10K
  h15p : H15p
  /-- the record of each good plaquette, for the site basis `b` given by `sbas_exists`; free: the constants `T`, the rank rule, the constants `cst` of C.4 -/
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : FH.R4.Tl, T.Ok ∧ ∃ (rk₀ : FH.B.RankRule) (cst : CstF), @OnD (FH.R4.item3 T) T Cf D rk₀ (sbas_exists hD).some cst

theorem gen_of (a : Assumed) {D : Local} (hD : D.Good) {T : FH.R4.Tl} (hT : T.Ok) {Cf : ℝ → ℝ} {b : SBas D} {cst : CstF} {rk₀ : FH.B.RankRule}
    (hC : ∀ [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {C₅ Cr : Fix3 → ℝ} {t1 t2 t3 t4 : Fix3 → Thr}, CstB Cf D cst t1 → InpB D b cst C₅ Cr t2 → CanB D b cst t3 → LCbr D b cst rk t4 → FHGR.U.C10T2 rk (modelP D (prefB D b cst)))
    (o : @OnD (FH.R4.item3 T) T Cf D rk₀ b cst) : @FH.T.U.R3G.OnD (FH.R4.item3 T) D rk₀ (modelP D (prefB D b cst)) 0 := by
  letI := FH.R4.item3 T
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := modelP_fields hD (prefB D b cst)
  have g1 := FH.HX.Pm.G_1_modelP hD (prefB D b cst)
  obtain ⟨q1, q2⟩ := modelP_cond hD (prefB D b cst) g1 FH.HX.Pm.G_4_proof
  obtain ⟨t1, h1⟩ := o.cstB
  obtain ⟨C₅, Cr, t2, h2⟩ := o.inpB
  obtain ⟨t3, h3⟩ := o.canB
  obtain ⟨t4, h4⟩ := o.lcb
  exact { ca := le_rfl
          tie := p2
          bc := ⟨o.rkB, o.rkL, c10T_of (hC h1 h2 h3 h4) o.srcW, prefS_of o.sym, o.b10⟩
          g9 := { ok := p1, pbd := q1, id19 := p3, g1 := q2, scr7 := o.scr7, cmp7 := o.cmp7, term7 := o.term7, clear := o.clear, top := o.top, trace := o.trace, pin := o.pin }
          core := { facts := FHGR.U.R3.facts_of hD (FH.R4.evenP _ _), trans := p4, meas := p6, holZ := p7, cvxT := p8, g5 := o.g5, g6 := o.g6, rules := o.rules, g12 := FHGR.G12_of hD.τpos o.g5 o.eig, jen := o.jen, expM := o.expM, shell := o.shell, cut27 := o.cut27, f4b := o.f4b, cutN := o.cutN, cutT := o.cutT, f4u := o.f4u }
          eps2 := o.eps2, g1 := g1, d4 := o.d4, h1 := o.h1, h14 := o.h14, h15 := o.h15, h16 := o.h16, partD := fun h => by
            obtain ⟨e, he, H⟩ := o.partD h
            exact ⟨e, he, fun e2s h1 h2 F hF hτ Cs hs ps hp hSt => by
              obtain ⟨dc, Pal, Cp, -, k⟩ := H e2s h1 h2 F hF hτ Cs hs ps hp hSt
              exact ⟨dc, Pal, Cp, k⟩⟩
          meas := o.meas, b12 := o.b12, b13 := o.b13, f1 := o.f1, f6 := o.f6, f12 := o.f12, f17 := o.f17, f20 := o.f20, f22 := o.f22, exF := FH.R4.exF_T hT hD.τpos }

/-- **THEOREM 0.1** (the concrete statement) from the list with the definite prefix -/
theorem Theorem_0_1_of_assumed (a : Assumed) : FH.A.Theorem_0_1 := by
  obtain ⟨Cf, hC⟩ := c10B a.c10
  exact FH.T.U.R3G.Theorem_0_1_of_assumed ⟨a.sob, a.e11, a.e12, a.e15, FH.HX.Pm.G_4_proof, a.h15p, fun D hD => by
    obtain ⟨T, hT, rk₀, cst, o⟩ := a.onD Cf D hD
    exact ⟨FH.R4.item3 T, rk₀, modelP D (prefB D _ cst), 0, gen_of a hD hT (fun h1 h2 h3 h4 => hC h1 h2 h3 h4) o⟩⟩
/-- `PrefOut2` holds for the prefix of the list -/
theorem out_of {T : FH.R4.Tl} {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF} {rk₀ : FH.B.RankRule} (o : @OnD (FH.R4.item3 T) T Cf D rk₀ b cst) : PrefOutT T Cf D b cst (pull (FH.W.rkF rk₀)) (prefB D b cst) := by
  letI := FH.R4.item3 T
  obtain ⟨t1, h1⟩ := o.cstB
  obtain ⟨C₅, Cr, t2, h2⟩ := o.inpB
  obtain ⟨t3, h3⟩ := o.canB
  obtain ⟨t4, h4⟩ := o.lcb
  exact prefB_out h1 h2 h3 h4
end FH.PB
#print axioms FH.PB.Theorem_0_1_of_assumed
#print axioms FH.PB.out_of
