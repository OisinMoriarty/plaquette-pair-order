/-
FH.RZ_Close: the closing file. Theorem 0.1 from THREE propositions, each separate and universal in the constants:
  NeedLcb    the local bridge (C12), exteriors with simple clocks and no free pin at g = 0 (NP.SimplePath.TestBridge)
  NeedRules  Steps 2 and 3 of G.10 (StateRules), with everything that follows from NeedLcb as premise (Known)
  NeedH13    H.13 with cutoff (H13x), with Known and StateRules as premises (K.core gives CoreX)
NeedShiftU (translation of the stages) is stated and PROVED (shiftU). Order: lcb, shift, rules, h13; no circle.
No common choice of T and cst is assumed: it is made here (T0, cstVar), `setup_exists`, and the class is not empty.
CONDITIONAL on the three Need propositions, which are open here.
-/
import FH.Clip_NP_Route_All
import FH.RZ_Trace
import FH.RZ_H1
import FH.RZ_S14
import FH.RQ_Exterior
import FH.P84S_Sym
import FH.TT_Final
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ
open FH.R8
open FH.R5 (Tl item3 Fit Itm exF_T)
open FH.R6 (prefB prefS_of CstB6 prefSy_of)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)
open FH.PB (sbas_exists)

/-- the actual rank rule -/
abbrev RK : FHG.RankRule := pull (FH.W.rkF (FH.K.rkK FH.b₀))
/-- the actual basis -/
abbrev bs {D : Local} (hD : D.Good) : SBas D := (sbas_exists hD).some

/-- What is known of the constants, for one `T` and one `cst`. All of it is realised by `setup_exists`. -/
structure Setup (Cf : ℝ → ℝ) (T : Tl) (D : Local) (cst : CstF) : Prop where
  ok : T.Ok
  raw : 1024^7 ≤ T.Cra
  hs : ∀ x, T.hs x ≤ 1/1024
  c0 : ∀ x, 2 ≤ T.C0t x
  cb : ∃ t, @CstB6 (item3 T) Cf D cst t ∧ @FH.CN.CstLC (item3 T) D cst t

theorem Setup.mono {Cf Cg : ℝ → ℝ} {T : Tl} {D : Local} {cst : CstF} (h : Setup Cg T D cst) (le : ∀ x, Cf x ≤ Cg x) : Setup Cf T D cst := by
  obtain ⟨t,h1,h2⟩ := h.cb
  letI := item3 T
  exact ⟨h.ok,h.raw,h.hs,h.c0,t,FH.HY.CstB6.mono h1 le,h2⟩

/-- an explicit list with `T.Ok` -/
def T00 : FH.R5.Tl where
  Cra := 1
  Cgen := 12
  cP := FH.b₀
  hs := fun _ => 1
  C0t := fun _ => 0
  rt := fun _ => 0
  C4t := fun _ => 300

/-- the same with the bounds of FH.R8_Cst -/
def T0 : Tl := FH.R8.bounded (FH.R8.test7 T00)

theorem T0_ok : T0.Ok :=
  FH.R8.bounded_ok (FH.R8.test7_ok (T:=T00) ⟨le_rfl,le_rfl,⟨1,one_pos,by simp [T00]⟩,fun _ => one_pos,fun _ => le_rfl⟩)

/-- the choice of the constants, for every `D` and every requirement `Cf` -/
theorem setup (Cf : ℝ → ℝ) (D : Local) : Setup Cf T0 D (cstVar Cf D) :=
  ⟨T0_ok,bounded_raw _,bounded_hs _,fun _ => le_max_left _ _,
    fun _ => ⟨1,fun _ _ _ _ => 1,1,one_pos⟩,cstJoint _ _ _ _⟩

/-- the constants exist, and the class of parameters they speak about is not empty at `τ = D.τ` -/
theorem setup_exists (Cf : ℝ → ℝ) (D : Local) (hD : D.Good) : ∃ T cst, Setup Cf T D cst ∧
    ∃ F : Fix3, @FHGR.U.Adm3 (item3 T) F ∧ F.X.P₀.τ = D.τ := by
  obtain ⟨F,h,e,-⟩ := exF_T T0_ok hD.τpos 1 1 0 one_pos one_pos le_rfl (fun _ => 1) (fun _ => one_pos) 1 one_pos (fun _ => 0) (fun _ => 0)
  exact ⟨T0,_,setup Cf D,F,h,e⟩

/-- Everything proved from `lcb` alone (`known_of`): premises that `rules` and `h13` may use. -/
structure Known (T : Tl) (D : Local) (hD : D.Good) (cst : CstF) : Prop where
  lcb : ∃ t, @FH.RiskH.NP.SimplePath.TestBridge (item3 T) D (bs hD) cst RK t
  shift : ∃ t, @FH.CY.GT.NeedShift (item3 T) D (bs hD) cst t
  sym : @FH.SY.SymR (item3 T) D (bs hD) cst
  top : @TopStepS (item3 T) RK (modelP D (prefB D (bs hD) cst))
  trace : @FHGR.U.TraceB (item3 T) RK (modelP D (prefB D (bs hD) cst))
  topL : ∀ A > 0, ∃ t, @FH.CY.GT.TopBrL (item3 T) D (bs hD) cst RK A t
  bc : @PartBC (item3 T) (FH.K.rkK FH.b₀) (modelP D (prefB D (bs hD) cst))
  g9 : @FHGR.U.X.RestG9 (item3 T) RK (modelP D (prefB D (bs hD) cst))
  lcin : ∃ Clow > 0, @FH.HY.LCin (item3 T) RK (modelP D (prefB D (bs hD) cst)) Clow
  /-- H.1, H.14, H.15, H.16 wait only for H.13 -/
  part : @FH.HX.Pe.H13x (item3 T) RK D (modelP D (prefB D (bs hD) cst)) FH.HY.prof → @FH.T.U.H1hypU (item3 T) RK D (modelP D (prefB D (bs hD) cst)) ∧ @FH.T.U.X.H14x (item3 T) RK D (modelP D (prefB D (bs hD) cst)) ∧ @FH.T.U.X.H15x (item3 T) RK D (modelP D (prefB D (bs hD) cst)) ∧ @FH.T.U.X.H16x (item3 T) RK D (modelP D (prefB D (bs hD) cst))
  eps2 : @Eps2N (item3 T) RK (modelP D (prefB D (bs hD) cst))
  /-- the core of Part G waits only for the rules -/
  core : @FH.O87.StateRules (item3 T) RK (modelP D (prefB D (bs hD) cst)) → @FHGR.U.X.CoreX (item3 T) RK (modelP D (prefB D (bs hD) cst))

/-- **INPUT 1.** (C12) at the exteriors with simple free clocks, without a free pin at `g = 0`. -/
def NeedLcb : Prop := ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup Cf T D cst →
  ∃ t, @FH.RiskH.NP.SimplePath.TestBridge (item3 T) D (bs hD) cst RK t

/-- PROVED below (`shiftU`). -/
def NeedShiftU : Prop := ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup Cf T D cst →
  ∃ t, @FH.CY.GT.NeedShift (item3 T) D (bs hD) cst t

/-- **INPUT 2.** Steps 2 and 3 of G.10. -/
def NeedRules : Prop := ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup Cf T D cst →
  Known T D hD cst → @FH.O87.StateRules (item3 T) RK (modelP D (prefB D (bs hD) cst))

/-- **INPUT 3.** H.13. -/
def NeedH13 : Prop := ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup Cf T D cst →
  Known T D hD cst → @FH.O87.StateRules (item3 T) RK (modelP D (prefB D (bs hD) cst)) →
  @FH.HX.Pe.H13x (item3 T) RK D (modelP D (prefB D (bs hD) cst)) FH.HY.prof

theorem shiftU : NeedShiftU := ⟨fun _ => 0,fun T D hD cst S => by
  obtain ⟨t,h,-⟩ := S.cb
  letI := item3 T
  exact FH.TT.need_shift hD (bs hD) h⟩

theorem partH : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (_hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.RiskH.NP.SimplePath.Paired D b cst rk t4 → (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) → FH.HY.A11 D b → ∀ Clow > 0, FH.HY.LCin rk (FH.P.modelP D (prefB D b cst)) Clow → FH.HX.Pe.H13x rk D (FH.P.modelP D (prefB D b cst)) FH.HY.prof →
      H1hypU rk D (FH.P.modelP D (prefB D b cst)) ∧ H14x rk D (FH.P.modelP D (prefB D b cst)) ∧ H15x rk D (FH.P.modelP D (prefB D b cst)) ∧ H16x rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨C1, H1⟩ := Route.H1p_of
  obtain ⟨C2, H2⟩ := Route.S14x_of
  refine ⟨fun x => max (C1 x) (C2 x), fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 h5 hA Clow hCl hlc h13 => ?_⟩
  exact FH.HX.Pe.partH_modelP hD rk _ FH.HY.prof_ok (H1 hD (FH.HY.CstB6.mono h1 fun x => le_max_left _ _) hLC h4 h5 Clow hCl hlc) (H2 hD (FH.HY.CstB6.mono h1 fun x => le_max_right _ _) hLC h4 h5 hA Clow hCl hlc) h13

set_option maxHeartbeats 2000000 in
theorem known_of : ∃ C : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup C T D cst →
    (∃ t, @FH.RiskH.NP.SimplePath.TestBridge (item3 T) D (bs hD) cst RK t) → Known T D hD cst := by
  obtain ⟨Cy, hY⟩ := FH.RiskH.NP.Track.item
  obtain ⟨Cf, hC⟩ := FH.RiskH.NP.Track.c10_CN
  obtain ⟨Ce, hE⟩ := FH.RiskH.NP.Track.eps2
  obtain ⟨Ch, hH⟩ := partH
  obtain ⟨Ct, hTr⟩ := trace_of_test
  obtain ⟨Cs, hS⟩ := RQ.top_of_test
  refine ⟨fun x => max (max (max (max (max (Cf x) (Ch x)) (Ce x)) (FH.R6.CN.C40 x)) (Cy x)) (max (Ct x) (Cs x)),fun T D hD cst o l => ?_⟩
  have hT : T.Ok := o.ok
  letI := item3 T
  let b := bs hD
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := modelP_fields hD (prefB D b cst)
  have g1 := FH.HX.Pm.G_1_modelP hD (prefB D b cst)
  obtain ⟨q1, q2⟩ := modelP_cond hD (prefB D b cst) g1 FH.HX.Pm.G_4_proof
  obtain ⟨t1,hreq₀,hLC⟩ := o.cb
  have hreq : CstB6 (fun x => max (max (max (max (Cf x) (Ch x)) (Ce x)) (FH.R6.CN.C40 x)) (Cy x)) D cst t1 := FH.HY.CstB6.mono hreq₀ (fun _ => le_max_left _ _)
  have hy : CstB6 Cy D cst t1 := FH.HY.CstB6.mono hreq (fun _ => le_max_right _ _)
  have h0 : CstB6 (fun x => max (max (max (Cf x) (Ch x)) (Ce x)) (FH.R6.CN.C40 x)) D cst t1 :=
    FH.HY.CstB6.mono hreq (fun _ => le_max_left _ _)
  have h1 : CstB6 (fun x => max (max (Cf x) (Ch x)) (Ce x)) D cst t1 :=
    FH.HY.CstB6.mono h0 (fun _ => le_max_left _ _)
  have hc13 : CstB6 FH.R6.CN.C40 D cst t1 :=
    FH.HY.CstB6.mono h0 (fun _ => le_max_right _ _)
  obtain ⟨t3, h3⟩ := FH.CT.cht hD b cst
  obtain ⟨t4, h4⟩ := (FH.RiskH.NP.SimplePath.paired_iff_test hD hc13 h3).mpr l
  have hsym : FH.SY.SymR D b cst := FH.P84S.sym hD hreq
  have hsh : ∃ t, FH.CY.GT.NeedShift D b cst t := FH.TT.need_shift hD b hreq
  have h5 : ∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst RK A t := fun A hA => by
    obtain ⟨_, n⟩ := hsh
    obtain ⟨_, e⟩ := FH.CY.GT.energy_of_need hreq n
    exact FH.RZ.GT.topL_of hD hc13 hLC h3 h4 e A hA
  have hct : CstB6 Ct D cst t1 := FH.HY.CstB6.mono hreq₀ (fun _ => (le_max_left _ _).trans (le_max_right _ _))
  have hcs : CstB6 Cs D cst t1 := FH.HY.CstB6.mono hreq₀ (fun _ => (le_max_right _ _).trans (le_max_right _ _))
  have htop := hS hT (fun _ => le_rfl) hD hcs hLC l
  have htr : FHGR.U.TraceB RK (modelP D (prefB D b cst)) := hTr hD hct hLC l
  have cfch : CstB6 (fun x => max (Cf x) (Ch x)) D cst t1 :=
    FH.HY.CstB6.mono h1 (fun _ => le_max_left _ _)
  have ce : CstB6 Ce D cst t1 := FH.HY.CstB6.mono h1 (fun _ => le_max_right _ _)
  have cc : CstB6 Cf D cst t1 := FH.HY.CstB6.mono cfch (fun _ => le_max_left _ _)
  have ch : CstB6 Ch D cst t1 := FH.HY.CstB6.mono cfch (fun _ => le_max_right _ _)
  have cz := hC hD cc hLC h3 h4
  have sy := prefS_of (FH.SY.symT_of hD cc hsym)
  obtain ⟨hb10,hclear⟩ := FH.RiskC.both hD cc q1 cz sy
  have bc : PartBC (FH.K.rkK FH.b₀) (modelP D (prefB D b cst)) :=
    ⟨FH.K.rkK_ok _, FH.K.rkK_loc _, cz, sy, hb10⟩
  obtain ⟨Clow, hc, hl⟩ := lcin_of (FHGR.U.W.field_lc0 bc q1)
  have hpart := hH hD ch hLC h4 h5 (FH.PH.A11_of hD b) Clow hc hl
  obtain ⟨_,hcan⟩ := FH.CN.canB6_of hD hy h3
  have cmp := hY hD hy hLC hcan h4 bc q1 (FH.RiskH.NP.Cycle.common hD hc13 hLC h4)
  have g9 : FHGR.U.X.RestG9 (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) :=
    { ok := p1, pbd := q1, id19 := p3, g1 := q2, scr7 := FH.Sc7.item hD b cst hT bc.rkB bc.c10, cmp7 := cmp, term7 := FH.Tm7.item hD b cst, clear := hclear, top := htop, trace := htr, pin := FH.RiskH.NP.Cycle.pin hD hc13 hLC h4 cz }
  have g7 := FHGR.U.X.G7v_of (FHGR.U.W.field_rkc bc) q1 g9.scr7 g9.cmp7 g9.term7
  obtain ⟨_,_,_,_,hm,hn⟩ := FH.HX.near_of_TieS hD le_rfl
    (FH.P.modelP_TieS D (prefB D b cst)) g1 FH.HX.Pm.G_4_proof
  obtain ⟨Cs',_,ps,_,st⟩ := FH.T.stdN_of p1 hm hn
  have st' : StdAt (modelP D (prefB D b cst)) Cs' ps := fun F hF hτ => st F hF.ok hτ
  have sh16 := FH.RiskH.NP.Cycle.shell hD hc13 hLC h4 q1 cz sy g7 st'
  have hcore : FH.O87.StateRules RK (modelP D (prefB D b cst)) → FHGR.U.X.CoreX (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := fun ru =>
    { facts := FHGR.U.R3.facts_of hD (FH.R4.evenP _ _), trans := p4, meas := p6, holZ := p7, cvxT := p8, g5 := FH.HX.U.G_5_modelP hD _, g6 := FH.HX.U.G_6_modelP hD _, rules := FH.O87.recover ru, g12 := FH.HX.U.G_12_modelP hD _, jen := FH.HX.U.jen_field hD bc g9 (prefSy_of (FH.SY.msyB hD (b := b) cc)), expM := FH.HX.Ex.expM_proof hD _, shell := sh16, cut27 := FH.HX.Cu.cut27_all _, f4b := FH.F8.f4b hD bc, cutN := FH.HX.Cu.cutN_all _, cutT := FH.HX.Cu.cutT_modelP hD bc, f4u := FH.F8.f4u hD bc }
  exact ⟨l,hsh,hsym,htop,htr,h5,bc,g9,⟨Clow,hc,hl⟩,hpart,hE hD ce hLC h3 h4 p1 (FHGR.U.X.G_9_of bc g9).1,hcore⟩


/-- **Theorem 0.1 from the three open propositions.** -/
theorem Theorem_0_1_of_needs (l : NeedLcb) (r : NeedRules) (h : NeedH13) : FH.A.Theorem_0_1 := by
  obtain ⟨C0,K⟩ := known_of
  obtain ⟨C1,l⟩ := l
  obtain ⟨C2,r⟩ := r
  obtain ⟨C3,h⟩ := h
  refine FH.T.U.R3G.Theorem_0_1_of_assumed ⟨FHE.Sob_proof, FHE.E_11_proof, FHE.E_12_proof, FHE.E_15_3_proof, FH.HX.Pm.G_4_proof, FH.HX.U.h15p_proof, fun D hD => ?_⟩
  let C : ℝ → ℝ := fun x => max (max (C0 x) (C1 x)) (max (C2 x) (C3 x))
  let T := T0
  let cst := cstVar C D
  have S : Setup C T D cst := setup C D
  have hT : T.Ok := S.ok
  have K := K T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_left _ _)) (l T D hD cst (S.mono fun _ => (le_max_right _ _).trans (le_max_left _ _)))
  have ru := r T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_right _ _)) K
  have h13 := h T D hD cst (S.mono fun _ => (le_max_right _ _).trans (le_max_right _ _)) K ru
  letI := item3 T
  let b := bs hD
  have bc := K.bc
  have g9 := K.g9
  have core := K.core ru
  obtain ⟨H1,H14,H15,H16⟩ := K.part h13
  have g1 := FH.HX.Pm.G_1_modelP hD (prefB D b cst)
  obtain ⟨-, p2, -⟩ := modelP_fields hD (prefB D b cst)
  refine ⟨item3 T, FH.K.rkK FH.b₀, modelP D (prefB D b cst), 0, ?_⟩
  have u12 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0, StdAt (modelP D (prefB D b cst)) Cs ps → FH.U.F_12v (FH.W.rkF (FH.K.rkK FH.b₀)) (XF F Cs ps) :=
    fun _ hf ht _ hc _ hp st => FH.QG.SH.MF.Tr.R12.f12 (FH.K.rkK_ok _) (FH.K.measOk_of (FH.K.rkK_M _))
      hD (prefB D b cst) hf ht hc hp st
  have dk : PartK8 T (modelP D (prefB D b cst)) (FH.W.rkF (FH.K.rkK FH.b₀)) :=
    partK8_proved ⟨D, hD, prefB D b cst, rfl⟩ (FH.DT.Mirror.model _ _ _)
      (fun _ hf => by unfold FHGR.U.Adm3 at hf; exact hf) bc g9 core
  exact { ca := le_rfl
          tie := p2
          bc := bc
          g9 := g9
          core := core
          eps2 := K.eps2, g1 := g1, d4 := FH.R7.d4_proof hD hT _, h1 := H1, h14 := H14, h15 := H15, h16 := H16, partD := fun h => by
            obtain ⟨e, he, H⟩ := partK_of8 ⟨D, hD, prefB D b cst, rfl⟩ (FH.DT.Mirror.model _ _ _) hT S.raw S.hs (fun _ h => by unfold FHGR.U.Adm3 at h; exact h) bc g9 core dk h
            exact ⟨e, he, fun e2s h1 h2 F hF hτ Cs hs ps hp hSt => by
              obtain ⟨dc, Pal, Cp, -, k⟩ := H e2s h1 h2 F hF hτ Cs hs ps hp hSt
              exact ⟨dc, Pal, Cp, k⟩⟩
          meas := FH.K.measOk_of (FH.K.rkK_M _),
          b13 := fun _ hf _ _ hc _ hp _ => FH.BP.item (FH.K.rkK_ok _) hT (by unfold FHGR.U.Adm3 at hf; exact hf) hc hp,
          b12 := fun _ hf _ _ hc _ hp _ => FH.S8.item hT (by unfold FHGR.U.Adm3 at hf; exact hf) hc hp,
          f1 := fun _ hf _ _ hc _ hp _ => FH.W8.f1 _ hT (by unfold FHGR.U.Adm3 at hf; exact hf) hc hp,
          f6 := fun _ hf ht _ hc _ hp st => FH.N8.f6 _ hD (prefB D b cst) hf ht hc hp st, f12 := u12, f17 := fun _ hf ht _ hc _ hp st => FH.I17.item hD (prefB D b cst) hf ht hc hp st, f20 := FH.RiskF.item hD b cst, f22 := FH.U22.item hD (prefB D b cst), exF := exF_T hT hD.τpos }

/-- the wider bridge (all exteriors) implies the needed one -/
theorem lcb_of_all (h : ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup Cf T D cst →
    ∃ t, @FH.CN.C12Bridge (item3 T) D (bs hD) cst RK t) : NeedLcb := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun T D hD cst S => ?_⟩
  letI := item3 T
  obtain ⟨t,h⟩ := h T D hD cst S
  exact ⟨t,RQ.test_of_all h⟩

#print axioms setup_exists
#print axioms shiftU
#print axioms known_of
#print axioms Theorem_0_1_of_needs
end FH.RZ
