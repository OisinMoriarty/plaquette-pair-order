/-
FH.U_GAll: Part G from its named assumptions, REPAIRED. `CoreU` replaces `Core` of FH.GR_All, which has no instance for the zero prefix (`FHG.Q.no_core`:
`ExpM` is false for an arbitrary slope), so that `partG` said nothing. All fields are the repaired ones of FH.U_G*; F.19 (from Part F), Part H and the three
forms of Theorem C.11 are no longer fields: the last follow from the single field `c11`.
No axioms, no `sorry`.
-/
import FH.U_C11
import FH.U_G7
import FH.U_G10
import FH.U_G13
import FH.U_G20
import FH.U_Dens
import FH.GR_10b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FHG
open FH hiding RankRule MPot Marks PotOkM
set_option linter.unusedSectionVars false
variable [Item3]
variable (rk : RankRule) (M : Model)

/-- the assumptions left in Part G. Lines: the working text.md. -/
structure CoreU : Prop where
  /-- glue: data of the model (item 1): signs, `A ≥ (g₀/ε²)∑π_x` -/
  ok : M.Ok
  /-- glue: the rank of a cap does not read charges (B.D3, rank rule) -/
  rkc : RkCh rk
  /-- result of the text: Lemma G.5 -/
  g5 : G_5 M
  /-- result of the text: Lemma G.6 -/
  g6 : G_6 M
  /-- result of the text: the facts on `P_d` used in the proof of Theorem G.14 -/
  facts : Facts rk M
  /-- standard: `|p| ≤ C` -/
  pbd : Pbd M
  /-- result: Theorem B.13 and Lemma B.12 for the actual kernels (Lemma G.7, range 1) -/
  scr7 : Scr7 rk M
  /-- result: Lemma G.7, range 2, items (i)-(v) -/
  cmp7 : Cmp7 rk M
  /-- result: Lemma G.7, terminal sides (Theorem D.4, Jensen) -/
  term7 : Term7 rk M
  /-- result: Proposition C.10 at `y = 0` (l. 1194) -/
  c10z : C10z rk M
  /-- result: Theorem B.10(2) and Lemma F.1 at rate 0 (l. 1154) -/
  lc0 : LC0 rk M
  /-- result: the clearing of Theorem B.10 for the actual kernels (Theorem G.8) -/
  clear : Clear rk M
  /-- result: Theorem C.11(a), (b) at rate 0 (l. 1235) -/
  c11 : C11pre rk M
  /-- result: Proposition C.10, Lemma C.8 at real fields (l. 1168, 1194) -/
  c10y : C10y rk M
  /-- result: flag step and edge step of Theorem G.9(a) -/
  top : TopStep rk M
  /-- result: Theorems C.11(e), C.12(d) (l. 1245, 1291) -/
  trace : TraceB rk M
  /-- result: (G19) -/
  id19 : Id19 M
  /-- result: Theorem G.9(c), steps 2, 3 (Theorem C.13) -/
  pin : PinOff rk M
  /-- result: Lemma G.1 for the doubled trace -/
  g1 : G1per M
  /-- result: steps 1-3 of Theorem G.10 -/
  rules : Rules10 rk M
  /-- result: the eigenvector step of Lemma G.12 -/
  eig : Eig12 M
  /-- result: the Jensen step of Lemma G.13 -/
  jen : Jen13 rk M
  /-- standard: reflection symmetry of the exact trace -/
  trans : Trans13 M
  /-- result: Lemma B.8 with (B28) (Lemma G.15) -/
  expM : ExpM M
  /-- standard: measurability in the times -/
  meas : MeasG M
  /-- result: the construction of Theorem G.16 up to (G33) -/
  shell : Shell16 rk M
  /-- result: Lemma B.7(2) around the inner cube -/
  cut27 : Cut27 M
  /-- result: Lemma F.4 for one box, one field -/
  f4b : F4b rk M
  /-- result: Lemma B.7 for a division into boxes -/
  cutN : CutN M
  /-- result: Lemma B.7 for a torus cut into boxes -/
  cutT : CutT rk M
  /-- result: Lemma F.4 with pins at rate `≤ e^{-R^{κ₁}}`; `C₃` fixed by `C₁` -/
  f4u : F4uC rk M
  /-- standard: Hölder -/
  holZ : HolZ M
  /-- standard: Hölder for the periodic pressure -/
  cvxT : CvxT M
  /-- result: Theorem C.12(d), (A1): change of the prefix between comparable sides -/
  preCh : PreCh rk M

/-- **Part G from the repaired assumptions**: Theorems G.9, G.10; for each `h` (Part H), with one set of constants, G.17, G.18, G.19, G.20 -/
theorem partGU (c : CoreU rk M) : G_8 rk M ∧ G_9 rk M ∧ G_10L rk M ∧ C11at rk M ∧ C11tl rk M ∧ G_14 rk M ∧ G_15 M ∧ G_16 rk M ∧
    ∀ h : HC, ∃ Cper > 0, ∃ e2s > 0, G_17 rk M h Cper e2s ∧ G_18 rk M h e2s ∧ G_19 rk M h e2s ∧ G_20 rk M h e2s ∧
      ∃ cq > 0, ∀ C1, ∃ Cq, DensG rk M h e2s C1 cq Cq := by
  have g7 := G7v_of c.rkc c.pbd c.scr7 c.cmp7 c.term7
  have g8 := G8_of g7 c.c10z c.lc0 c.clear
  have g9 := G9_of c.ok.pos.1 g7 g8 c.c10y c.top c.trace c.id19 c.pin c.g1
  have g10 := G10_of g9 c.rules
  have g12 := G12_of c.ok.pos.1 c.g5 c.eig
  have g13 := G13_of g9 c.jen c.trans
  have cD := c11D_of c.ok c.lc0 c.c11
  have g14 := G14_of c.ok c.g5 c.g6 g9 g12 g13 c.facts (a1at_of c.lc0 c.c11)
  have g15 := G15_of c.expM c.meas
  have g16 := G16_of g9 c.shell
  refine ⟨g8, g9, g10, c11at_of c.lc0 c.c11, c11tl_of c.lc0 c.c10z c.c11, g14, g15, g16, fun h => ?_⟩
  obtain ⟨cp, h1, Cp, h2, e2, h3, h4, -, h6⟩ := G17_full c.ok g14 g15 g16 c.cut27 c.f4b c.pbd cD h
  exact ⟨Cp, h2, e2, h3, h6, G18_full c.ok h1 h2 h4 c.f4u.f4u c.cutT c.cutN c.cvxT c.holZ cD, G19_full c.ok h1 h2 h4 c.f4u.f4u c.cutT c.cutN c.cvxT c.holZ cD,
    G20_full c.ok h1 h2 h4 g15 g16 c.f4u.f4u c.cutT c.cutN c.cut27 c.cvxT c.holZ c.pbd cD c.preCh,
    cp, h1, dens_full c.ok h1 h2 h4 c.f4u c.cutT c.cutN c.cvxT c.holZ cD⟩

end FHGR.U
#print axioms FHGR.U.partGU
