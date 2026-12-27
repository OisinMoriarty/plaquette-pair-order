/-
FH.X_G: Part G from `PartBC` (FH.W_All), `RestG9` with the corrected inputs of Lemma G.7 (FH.X_G7), and `CoreX` with the corrected `Rules10`, `Shell16`, `HolZ` (FH.X_GB).
No axioms, no `sorry`.
-/
import FH.X_G7
import FH.X_GB
import FH.Y_G
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.X
open FHG
open FHGR.U.W hiding RestG9 G_9_of G8_of G9_of
open FH hiding RankRule MPot Marks PotOkM Graph Flag cstar ExtM Adm er n3
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk₀ : FH.B.RankRule} {M : Model}
local notation "rkG" => FH.T.pull (FH.W.rkF rk₀)

/-- the other inputs of Theorems G.8, G.9 (not derived) -/
structure RestG9 (rk : RankRule) (M : Model) : Prop where
  /-- GLUE -/
  ok : M.Ok
  /-- STANDARD -/
  pbd : Pbd M
  /-- RESULT: Theorem B.13, Lemma B.12 for the actual kernels (Lemma G.7, range 1); NEW in `scr7`, `cmp7`, `term7`: `m ∈ ∂p_∞(μ)`. NOT joined to `B_12R`, `B_13R`: skew factor, field `y`, prefix at `(y,g)` -/
  scr7 : Scr7 rk M
  /-- RESULT: Lemma G.7, range 2 -/
  cmp7 : Cmp7 rk M
  /-- RESULT: Lemma G.7, terminal sides -/
  term7 : Term7 rk M
  /-- RESULT: the clearing of Theorem B.10 at rate `g` -/
  clear : ClearS rk M
  /-- RESULT: flag and edge step of G.9(a) -/
  top : TopStepS rk M
  /-- RESULT: C.11(e), C.12(d) -/
  trace : TraceB rk M
  /-- RESULT: (G19) -/
  id19 : Id19 M
  /-- RESULT: C.13, C.12(b) -/
  pin : PinOffS rk M
  /-- RESULT: Lemma G.1 for the doubled trace -/
  g1 : G1per M
theorem G_9_of (h : PartBC rk₀ M) (r : RestG9 rkG M) : G_8S rkG M ∧ G_9 rkG M := by
  have g7 := G7v_of (field_rkc h) r.pbd r.scr7 r.cmp7 r.term7
  have g8 := G8_of g7 (field_c10z h) (field_lc0 h r.pbd) r.clear
  exact ⟨g8, G9_of r.ok.pos.1 g7 g8 (field_c10y h) r.top r.trace r.id19 r.pin r.g1⟩

/-- the assumptions left in Part G besides `FHGR.U.W.PartBC` and `RestG9` -/
structure CoreX (rk : FHG.RankRule) (M : Model) : Prop where
  /-- result of the text: Lemma G.5 -/
  g5 : G_5 M
  /-- result of the text: Lemma G.6 -/
  g6 : G_6 M
  /-- result of the text: what is left of the facts on `P_d` in the proof of Theorem G.14 (CORRECTED, FH.Y_GCite) -/
  facts : FHGR.U.Y.Facts rk M
  /-- result: steps 1-3 of Theorem G.10; NEW: (A1) for the prefix at `L` -/
  rules : Rules10 rk M
  /-- Lemma G.12. R5: the lemma itself in place of its eigenvector step `Eig12` (PROVED for `modelP`: `FH.HX.U.G_12_modelP`) -/
  g12 : G_12 M
  /-- result: the Jensen step of Lemma G.13 -/
  jen : Jen13 rk M
  /-- standard: reflection symmetry of the exact trace -/
  trans : Trans13 M
  /-- result: Lemma B.8 with (B28) (Lemma G.15) -/
  expM : ExpM M
  /-- standard: measurability in the times -/
  meas : MeasG M
  /-- result: the construction of Theorem G.16 up to (G33); NEW: (A1) for the prefixes at `D` and `d` -/
  shell : Shell16 rk M
  /-- result: Lemma B.7(2) around the inner cube -/
  cut27 : Cut27 M
  /-- result: Lemma F.4 for one box, one field, under S-prior(`D`) (CORRECTED, FH.Y_GCite) -/
  f4b : FHGR.U.Y.F4b rk M
  /-- result: Lemma B.7 for a division into boxes -/
  cutN : CutN M
  /-- result: Lemma B.7 for a torus cut into boxes -/
  cutT : CutT rk M
  /-- result: Lemma F.4 with pins at rate `≤ e^{-R^{κ₁}}`; `C₃` fixed by `C₁` -/
  f4u : F4uC rk M
  /-- standard: Hölder; NEW: (A1) for the prefix -/
  holZ : HolZ M
  /-- standard: Hölder for the periodic pressure -/
  cvxT : CvxT M


/-- **Part G from the corrected assumptions** -/
theorem partGX {rk₀ : FH.B.RankRule} {M : Model} (bc : FHGR.U.W.PartBC rk₀ M) (r : RestG9 (FH.T.pull (FH.W.rkF rk₀)) M) (c : CoreX (FH.T.pull (FH.W.rkF rk₀)) M) :
    let rk := FH.T.pull (FH.W.rkF rk₀)
    G_9 rk M ∧ G_10L rk M ∧ C11at rk M ∧ C11tl rk M ∧ ∀ h : HC, ∃ Cper > 0, ∃ e2s > 0, G_17 rk M h Cper e2s ∧ G_18 rk M h e2s ∧ G_19 rk M h e2s ∧ G_20 rk M h e2s ∧
      ∃ cq > 0, ∀ C1, ∃ Cq, DensG rk M h e2s C1 cq Cq := by
  intro rk
  obtain ⟨-, g9⟩ := G_9_of bc r
  obtain ⟨cAt, cD, cA, cTl⟩ := FHGR.U.W.c11_forms bc r.ok r.pbd
  have g10 := G10_of g9 c.rules cAt
  have g12 := c.g12
  have g13 := G13_of g9 c.jen c.trans
  have g14 := FHGR.U.Y.G14_of r.ok c.g5 c.g6 g9 g12 g13 r.id19 c.facts cA
  have g15 := G15_of c.expM c.meas
  have g16 := G16_of g9 c.shell cA
  refine ⟨g9, g10, cAt, cTl, fun h => ?_⟩
  obtain ⟨cp, h1, Cp, h2, e2, h3, h4, -, h6⟩ := FHGR.U.X.G17_full r.ok g14 g15 g16 c.cut27 c.f4b r.pbd cD h
  exact ⟨Cp, h2, e2, h3, h6, G18_full r.ok h1 h2 h4 c.f4u.f4u c.cutT c.cutN c.cvxT c.holZ cD, G19_full r.ok h1 h2 h4 c.f4u.f4u c.cutT c.cutN c.cvxT c.holZ cD,
    G20_full r.ok h1 h2 h4 g15 g16 c.f4u.f4u c.cutT c.cutN c.cut27 c.cvxT c.holZ r.pbd cD (FHGR.U.W.field_preCh bc r.ok r.pbd),
    cp, h1, dens_full r.ok h1 h2 h4 c.f4u c.cutT c.cutN c.cvxT c.holZ cD⟩


#print axioms G_9_of
#print axioms partGX
end FHGR.U.X
