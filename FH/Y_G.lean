/-
FH.Y_G: Part G from `PartBC`, `RestG9` (FH.W_All) and the fields `CoreY` that are left, with corrected `Facts`, `F4b`.
No axioms, no `sorry`.
-/
import FH.Y_GCite
import FH.W_All
import FH.U_GAll
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.Y
open FHG
open FH hiding RankRule MPot Marks PotOkM
set_option linter.unusedSectionVars false
variable [Item3]

/-- the assumptions left in Part G besides `FHGR.U.W.PartBC` and `FHGR.U.W.RestG9` -/
structure CoreY (rk : FHG.RankRule) (M : Model) : Prop where
  /-- result of the text: Lemma G.5 -/
  g5 : G_5 M
  /-- result of the text: Lemma G.6 -/
  g6 : G_6 M
  /-- result of the text: what is left of the facts on `P_d` in the proof of Theorem G.14 (CORRECTED, FH.Y_GCite) -/
  facts : Facts rk M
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
  /-- result: Lemma F.4 for one box, one field, under S-prior(`D`) (CORRECTED, FH.Y_GCite) -/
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


/-- **Part G from the corrected assumptions** -/
theorem partGY {rk₀ : FH.B.RankRule} {M : Model} (bc : FHGR.U.W.PartBC rk₀ M) (r : FHGR.U.W.RestG9 (FH.T.pull (FH.W.rkF rk₀)) M) (c : CoreY (FH.T.pull (FH.W.rkF rk₀)) M) :
    let rk := FH.T.pull (FH.W.rkF rk₀)
    G_9 rk M ∧ G_10L rk M ∧ C11at rk M ∧ C11tl rk M ∧ ∀ h : HC, ∃ Cper > 0, ∃ e2s > 0, G_17 rk M h Cper e2s ∧ G_18 rk M h e2s ∧ G_19 rk M h e2s ∧ G_20 rk M h e2s ∧
      ∃ cq > 0, ∀ C1, ∃ Cq, DensG rk M h e2s C1 cq Cq := by
  intro rk
  obtain ⟨-, g9⟩ := FHGR.U.W.G_9_of bc r
  obtain ⟨cAt, cD, cA, cTl⟩ := FHGR.U.W.c11_forms bc r.ok r.pbd
  have g10 := G10_of g9 c.rules
  have g12 := G12_of r.ok.pos.1 c.g5 c.eig
  have g13 := G13_of g9 c.jen c.trans
  have g14 := FHGR.U.Y.G14_of r.ok c.g5 c.g6 g9 g12 g13 r.id19 c.facts cA
  have g15 := G15_of c.expM c.meas
  have g16 := G16_of g9 c.shell
  refine ⟨g9, g10, cAt, cTl, fun h => ?_⟩
  obtain ⟨cp, h1, Cp, h2, e2, h3, h4, -, h6⟩ := FHGR.U.Y.G17_full r.ok g14 g15 g16 c.cut27 c.f4b r.pbd cD h
  exact ⟨Cp, h2, e2, h3, h6, G18_full r.ok h1 h2 h4 c.f4u.f4u c.cutT c.cutN c.cvxT c.holZ cD, G19_full r.ok h1 h2 h4 c.f4u.f4u c.cutT c.cutN c.cvxT c.holZ cD,
    G20_full r.ok h1 h2 h4 g15 g16 c.f4u.f4u c.cutT c.cutN c.cut27 c.cvxT c.holZ r.pbd cD (FHGR.U.W.field_preCh bc r.ok r.pbd),
    cp, h1, dens_full r.ok h1 h2 h4 c.f4u c.cutT c.cutN c.cvxT c.holZ cD⟩


#print axioms partGY
end FHGR.U.Y
