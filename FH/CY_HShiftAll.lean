/-
The conditional deduction of FH.R8_All without the fields cht (proved, FH.CT.cht) and topBr
(replaced by the translation identity NeedShift, open, files TT_).
-/
import FH.CY_HAll
import FH.CY_NeedShift
import FH.CT_Chart
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.R8
open FH.R5 (Tl item3 Fit Itm exF_T)
open FH.R6 (prefB prefS_of CstB6 prefSy_of)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)
open FH.PB (sbas_exists)

/-- The residual assertions for one plaquette at the specified constants. -/
structure AssertionsN [FHGR.U.Item3] (T : Tl) (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  /-- Only C12 of Lemma B.2 for separated markers and flags. C13 follows by induction. -/
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  /-- C.11(c), only reversal and axis reflections of the actual prefix. -/
  sym : FH.SY.SymR D b cst
  /-- RESULT: flag and edge step of G.9(a) -/
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: C.11(e), C.12(d) -/
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- Steps 2 and 3 of G.10 with the proved physical slab at L. -/
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- INPUT, files TT_: translation of the stage potentials on the torus. -/
  shift : ∃ t, FH.CY.GT.NeedShift D b cst t
  /-- H.13 with a proved cutoff. -/
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof


/-- The same constants must work for every assertion. -/
structure OnDN [FHGR.U.Item3] (T : Tl) (Cf : ℝ → ℝ) (D : Local) (rk₀ : FH.B.RankRule)
    (b : SBas D) (cst : CstF) : Prop extends AssertionsN T D rk₀ b cst where
  cstB : ∃ t, CstB6 Cf D cst t ∧ FH.CN.CstLC D cst t

/-- Complete hypothesis list. No admission, kernel, or prefix measurability field. -/
structure AssumedN : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @OnDN (item3 (bounded T)) (bounded T) Cf D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst

theorem AssumedN.toE (a : AssumedN) : AssumedE where
  onD Cf D hD := by
    obtain ⟨T, ok, cst, o⟩ := a.onD Cf D hD
    letI := item3 (bounded T)
    obtain ⟨_, hc, _⟩ := o.cstB
    obtain ⟨_, hs⟩ := o.shift
    exact ⟨T, ok, cst,
      { cht := FH.CT.cht hD _ cst
        lcb := o.lcb
        sym := o.sym
        top := o.top
        trace := o.trace
        rules := o.rules
        energy := energy_of_need hc hs
        h13 := o.h13
        cstB := o.cstB }⟩

theorem Theorem_0_1_of_shift (a : AssumedN) : FH.A.Theorem_0_1 := Theorem_0_1_of_energy a.toE

#print axioms Theorem_0_1_of_shift
end FH.CY.GT
