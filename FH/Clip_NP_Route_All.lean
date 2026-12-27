/-
FH.Route_All. Conditional deduction of Theorem 0.1 on the half-site trial cubes.
The separated local bridge and chart are shared by all the relevant stages.
No consistency or realizability of the remaining hypotheses is asserted.
-/
import FH.Clip_NP_Cycle_Shell
import FH.Clip_NP_Spin_All
import FH.Clip_NP_Track_C10
import FH.Clip_NP_Track_Sides
import FH.CY_Common
import FH.CY_TShell
import FH.U22_Item
import FH.O87_State
import FH.Clip_NP_CY_QPin
import FH.Y7_Item
import FH.R7_All
import FH.R8_LCin
import FH.R8_D
import FH.N8_Final
import FH.W8_Item
import FH.S8_Item
import FH.BP_Item
import FH.R8_Cst
import FH.SY_MeasR
import FH.SY_LawAll
import FH.E8_Eps
import FH.F8_All
import FH.CN_All
import FH.Plus_Lcb
import FH.J41_PartD
import FH.Ts17_Item
import FH.I17_Item
import FH.P12_Final
import FH.Sc7_Item
import FH.RF_All
import FH.RCB_All
import FH.HY_All
import FH.PH_A11
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.NP.Simple
open FH.R5 (Tl item3 Fit Itm exF_T)
open FH.R6 (prefB prefS_of CstB6 prefSy_of)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)
open FH.PB (sbas_exists)

/-- The residual assertions for one plaquette at the specified constants. -/
structure Assertions8 [FHGR.U.Item3] (T : Tl) (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  /-- C.11(d), one local chart between tori. -/
  cht : ∃ t, FH.CN.ChT D b cst t
  /-- C12 with simple free exterior clocks and separated marks and flags. C13 follows by induction. -/
  lcb : ∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst (pull (FH.W.rkF rk₀)) t
  /-- C.11(c), only reversal and axis reflections of the actual prefix. -/
  sym : FH.SY.SymR D b cst
  /-- RESULT: flag and edge step of G.9(a) -/
  top : TopStepS (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- RESULT: C.11(e), C.12(d) -/
  trace : FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- Steps 2 and 3 of G.10 with the proved physical slab at L. -/
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  /-- (C25) for the primitive marker lists on the tori of H.1 and H.14. -/
  topBr : ∃ t, FH.HY.TopBr D b cst (pull (FH.W.rkF rk₀)) t
  /-- H.13 with a proved cutoff. -/
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof


/-- The same constants must work for every assertion. -/
structure OnD8 [FHGR.U.Item3] (T : Tl) (Cf : ℝ → ℝ) (D : Local) (rk₀ : FH.B.RankRule)
    (b : SBas D) (cst : CstF) : Prop extends Assertions8 T D rk₀ b cst where
  cstB : ∃ t, CstB6 Cf D cst t ∧ FH.CN.CstLC D cst t

/-- Complete hypothesis list. No admission, kernel, or prefix measurability field. -/
structure Assumed8 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @OnD8 (item3 (bounded T)) (bounded T) Cf D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst

set_option maxHeartbeats 2000000 in
/-- The concrete statement of Theorem 0.1 from this list of inputs. -/
theorem Theorem_0_1_of_assumed8 (a : Assumed8) : FH.A.Theorem_0_1 := by
  obtain ⟨Cy, hY⟩ := FH.RiskH.NP.Track.item
  obtain ⟨Cf, hC⟩ := FH.RiskH.NP.Track.c10_CN
  obtain ⟨Ce, hE⟩ := FH.RiskH.NP.Track.eps2
  obtain ⟨Ch, hH⟩ := FH.RiskH.NP.Route.partH_prefB
  refine FH.T.U.R3G.Theorem_0_1_of_assumed ⟨FHE.Sob_proof, FHE.E_11_proof, FHE.E_12_proof, FHE.E_15_3_proof, FH.HX.Pm.G_4_proof, FH.HX.U.h15p_proof, fun D hD => ?_⟩
  obtain ⟨T₀, ok, cst, o⟩ := a.onD (fun x => max (max (max (max (Cf x) (Ch x)) (Ce x)) (FH.R6.CN.C40 x)) (Cy x)) D hD
  let T := bounded T₀
  have hT : T.Ok := bounded_ok ok
  letI := item3 T
  let b := (sbas_exists hD).some
  let rk₀ := FH.K.rkK FH.b₀
  refine ⟨item3 T, rk₀, modelP D (prefB D b cst), 0, ?_⟩
  have u12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.F_12v (FH.W.rkF rk₀) (XF F Cs ps) :=
    fun _ hf ht _ hc _ hp st => FH.QG.SH.MF.Tr.R12.f12 (FH.K.rkK_ok _) (FH.K.measOk_of (FH.K.rkK_M _))
      hD (prefB D b cst) hf ht hc hp st
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := modelP_fields hD (prefB D b cst)
  have g1 := FH.HX.Pm.G_1_modelP hD (prefB D b cst)
  obtain ⟨q1, q2⟩ := modelP_cond hD (prefB D b cst) g1 FH.HX.Pm.G_4_proof
  obtain ⟨t1,hreq,hLC⟩ := o.cstB
  have hy : CstB6 Cy D cst t1 := FH.HY.CstB6.mono hreq (fun _ => le_max_right _ _)
  have h0 : CstB6 (fun x => max (max (max (Cf x) (Ch x)) (Ce x)) (FH.R6.CN.C40 x)) D cst t1 :=
    FH.HY.CstB6.mono hreq (fun _ => le_max_left _ _)
  have h1 : CstB6 (fun x => max (max (Cf x) (Ch x)) (Ce x)) D cst t1 :=
    FH.HY.CstB6.mono h0 (fun _ => le_max_left _ _)
  have hc13 : CstB6 FH.R6.CN.C40 D cst t1 :=
    FH.HY.CstB6.mono h0 (fun _ => le_max_right _ _)
  obtain ⟨t3, h3⟩ := o.cht
  obtain ⟨t4, h4⟩ := (FH.RiskH.NP.SimplePath.paired_iff_test hD hc13 h3).mpr o.lcb
  obtain ⟨t5, h5⟩ := o.topBr
  have cfch : CstB6 (fun x => max (Cf x) (Ch x)) D cst t1 :=
    FH.HY.CstB6.mono h1 (fun _ => le_max_left _ _)
  have ce : CstB6 Ce D cst t1 := FH.HY.CstB6.mono h1 (fun _ => le_max_right _ _)
  have cc : CstB6 Cf D cst t1 := FH.HY.CstB6.mono cfch (fun _ => le_max_left _ _)
  have ch : CstB6 Ch D cst t1 := FH.HY.CstB6.mono cfch (fun _ => le_max_right _ _)
  have cz := hC hD cc hLC h3 h4
  have sy := prefS_of (FH.SY.symT_of hD cc o.sym)
  obtain ⟨hb10,hclear⟩ := FH.RiskC.both hD cc q1 cz sy
  have bc : PartBC rk₀ (modelP D (prefB D b cst)) :=
    ⟨FH.K.rkK_ok _, FH.K.rkK_loc _, cz, sy, hb10⟩
  obtain ⟨Clow, hc, hl⟩ := lcin_of (FHGR.U.W.field_lc0 bc q1)
  obtain ⟨H1, H14, H15, H16⟩ := hH hD ch hLC h4 h5 (FH.PH.A11_of hD b) Clow hc hl o.h13
  obtain ⟨_,hcan⟩ := FH.CN.canB6_of hD hy h3
  have cmp := hY hD hy hLC hcan h4 bc q1 (FH.RiskH.NP.Cycle.common hD hc13 hLC h4)
  have g9 : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) :=
    { ok := p1, pbd := q1, id19 := p3, g1 := q2, scr7 := FH.Sc7.item hD b cst hT bc.rkB bc.c10, cmp7 := cmp, term7 := FH.Tm7.item hD b cst, clear := hclear, top := o.top, trace := o.trace, pin := FH.RiskH.NP.Cycle.pin hD hc13 hLC h4 cz }
  have g7 := FHGR.U.X.G7v_of (FHGR.U.W.field_rkc bc) q1 g9.scr7 g9.cmp7 g9.term7
  obtain ⟨_,_,_,_,hm,hn⟩ := FH.HX.near_of_TieS hD le_rfl
    (FH.P.modelP_TieS D (prefB D b cst)) g1 FH.HX.Pm.G_4_proof
  obtain ⟨Cs,_,ps,_,st⟩ := FH.T.stdN_of p1 hm hn
  have st' : StdAt (modelP D (prefB D b cst)) Cs ps := fun F hF hτ => st F hF.ok hτ
  have sh16 := FH.RiskH.NP.Cycle.shell hD hc13 hLC h4 q1 cz sy g7 st'
  have core : FHGR.U.X.CoreX (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) :=
    { facts := FHGR.U.R3.facts_of hD (FH.R4.evenP _ _), trans := p4, meas := p6, holZ := p7, cvxT := p8, g5 := FH.HX.U.G_5_modelP hD _, g6 := FH.HX.U.G_6_modelP hD _, rules := FH.O87.recover o.rules, g12 := FH.HX.U.G_12_modelP hD _, jen := FH.HX.U.jen_field hD bc g9 (prefSy_of (FH.SY.msyB hD (b := b) cc)), expM := FH.HX.Ex.expM_proof hD _, shell := sh16, cut27 := FH.HX.Cu.cut27_all _, f4b := FH.F8.f4b hD bc, cutN := FH.HX.Cu.cutN_all _, cutT := FH.HX.Cu.cutT_modelP hD bc, f4u := FH.F8.f4u hD bc }
  have dk : PartK8 T (modelP D (prefB D b cst)) (FH.W.rkF rk₀) :=
    partK8_proved ⟨D, hD, prefB D b cst, rfl⟩ (FH.DT.Mirror.model _ _ _)
      (fun _ hf => by unfold FHGR.U.Adm3 at hf; exact hf) bc g9 core
  exact { ca := le_rfl
          tie := p2
          bc := bc
          g9 := g9
          core := core
          eps2 := hE hD ce hLC h3 h4 p1 (FHGR.U.X.G_9_of bc g9).1, g1 := g1, d4 := FH.R7.d4_proof hD hT _, h1 := H1, h14 := H14, h15 := H15, h16 := H16, partD := fun h => by
            obtain ⟨e, he, H⟩ := partK_of8 ⟨D, hD, prefB D b cst, rfl⟩ (FH.DT.Mirror.model _ _ _) hT (bounded_raw T₀) (bounded_hs T₀) (fun _ h => by unfold FHGR.U.Adm3 at h; exact h) bc g9 core dk h
            exact ⟨e, he, fun e2s h1 h2 F hF hτ Cs hs ps hp hSt => by
              obtain ⟨dc, Pal, Cp, -, k⟩ := H e2s h1 h2 F hF hτ Cs hs ps hp hSt
              exact ⟨dc, Pal, Cp, k⟩⟩
          meas := FH.K.measOk_of (FH.K.rkK_M _),
          b13 := fun _ hf _ _ hc _ hp _ => FH.BP.item (FH.K.rkK_ok _) hT (by unfold FHGR.U.Adm3 at hf; exact hf) hc hp,
          b12 := fun _ hf _ _ hc _ hp _ => FH.S8.item hT (by unfold FHGR.U.Adm3 at hf; exact hf) hc hp,
          f1 := fun _ hf _ _ hc _ hp _ => FH.W8.f1 _ hT (by unfold FHGR.U.Adm3 at hf; exact hf) hc hp,
          f6 := fun _ hf ht _ hc _ hp st => FH.N8.f6 _ hD (prefB D b cst) hf ht hc hp st, f12 := u12, f17 := fun _ hf ht _ hc _ hp st => FH.I17.item hD (prefB D b cst) hf ht hc hp st, f20 := FH.RiskF.item hD b cst, f22 := FH.U22.item hD (prefB D b cst), exF := exF_T hT hD.τpos }

/-- A specific admissible choice of the constants. This is a sufficient
    specialization of Assumed8. No claim is made that its residual assertions
    follow from those for an unspecified choice. -/
structure Concrete8 : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧
    @Assertions8 (item3 (bounded (test7 T))) (bounded (test7 T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some (cstVar Cf D)

theorem Concrete8.assumed (a : Concrete8) : Assumed8 := by
  refine ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, h⟩ := a.onD Cf D hD
  letI := item3 (bounded (test7 T))
  let t := fun (_ : Fix3) => (⟨1, fun _ _ _ _ => 1, 1, one_pos⟩ : Thr)
  exact ⟨test7 T, test7_ok hT, cstVar Cf D, h, t, cstJoint _ _ _ _⟩

theorem Theorem_0_1_of_concrete8 (a : Concrete8) : FH.A.Theorem_0_1 :=
  Theorem_0_1_of_assumed8 a.assumed

#print axioms Theorem_0_1_of_assumed8
#print axioms Theorem_0_1_of_concrete8
end FH.R8.NP.Simple

