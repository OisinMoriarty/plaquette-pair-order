/-
Toll, part 6. The closing theorem of FH.RZ_Close with the constants Price.spare (cstVar C D).
RZ.NeedLcb asks for TestBridge at every cst with Setup, also with ccl = 1 (cstVar has ccl = 1). The
route through NP.Rim needs ccl ≤ 1/2, so it does not give RZ.NeedLcb. Only one choice of cst is
needed in the closing theorem; here it is made with ccl = 1/2. NeedRules and NeedH13 are unchanged,
since they are stated for every cst with Setup.
CONDITIONAL on NeedCompareU, RZ.NeedRules, RZ.NeedH13, all INPUT here.
-/
import FH.Toll_Final
import FH.RZ_Close
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R8
open FH.R5 (Tl item3 Fit Itm exF_T)
open FH.R6 (prefB prefS_of CstB6 prefSy_of)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA
open FH.T (pull XF)
open FH.PB (sbas_exists)

open FH.RZ

/-- INPUT (S4). NeedCompare for the actual basis and rank rule; its premise Facts contains ccl ≤ 1/2. -/
def NeedCompareU : Prop := ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF),
  Setup Cf T D cst → @NeedCompare (item3 T) D (bs hD) cst RK

/-- ccl ≤ 1/2 for all parameters -/
def Half (cst : CstF) : Prop := ∀ (F : Fix3) (q : Par), (cq cst F q).ccl ≤ 1/2

/-- the field lcb at the constants with ccl ≤ 1/2 -/
theorem lcb_half (h : NeedCompareU) : ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF),
    Setup Cf T D cst → Half cst → ∃ t, @FH.RiskH.NP.SimplePath.TestBridge (item3 T) D (bs hD) cst RK t := by
  obtain ⟨C,h⟩ := h
  refine ⟨fun x => max (C x) (FH.R6.CN.C40 x),fun T D hD cst S half => ?_⟩
  obtain ⟨t,h1,_⟩ := (S.mono fun _ => le_max_right _ _).cb
  letI := item3 T
  exact test_of_need hD h1 (fun F _ _ q _ => half F q) (h T D hD cst (S.mono fun _ => le_max_left _ _))

theorem setup_spare (Cf : ℝ → ℝ) (D : Local) : Setup Cf T0 D (FH.RiskH.Price.spare (cstVar Cf D)) := by
  have S := setup Cf D
  obtain ⟨t,h1,h2⟩ := S.cb
  letI := item3 T0
  obtain ⟨a,c,_⟩ := FH.RiskH.Price.joint (cstVar Cf D) h1 h2
  exact ⟨S.ok,S.raw,S.hs,S.c0,t,a,c⟩

theorem spare_half (Cf : ℝ → ℝ) (D : Local) : Half (FH.RiskH.Price.spare (cstVar Cf D)) :=
  fun _ _ => le_of_eq rfl

set_option maxHeartbeats 2000000 in
/-- Theorem 0.1 from NeedCompareU, NeedRules and NeedH13. -/
theorem Theorem_0_1_of_compare (l : NeedCompareU) (r : NeedRules) (h : NeedH13) : FH.A.Theorem_0_1 := by
  obtain ⟨C0,K⟩ := known_of
  obtain ⟨C1,l⟩ := lcb_half l
  obtain ⟨C2,r⟩ := r
  obtain ⟨C3,h⟩ := h
  refine FH.T.U.R3G.Theorem_0_1_of_assumed ⟨FHE.Sob_proof, FHE.E_11_proof, FHE.E_12_proof, FHE.E_15_3_proof, FH.HX.Pm.G_4_proof, FH.HX.U.h15p_proof, fun D hD => ?_⟩
  let C : ℝ → ℝ := fun x => max (max (C0 x) (C1 x)) (max (C2 x) (C3 x))
  let T := T0
  let cst := FH.RiskH.Price.spare (cstVar C D)
  have S : Setup C T D cst := setup_spare C D
  have hT : T.Ok := S.ok
  have K := K T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_left _ _)) (l T D hD cst (S.mono fun _ => (le_max_right _ _).trans (le_max_left _ _)) (spare_half C D))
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

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.lcb_half
#print axioms FH.RiskH.NP.Toll.Theorem_0_1_of_compare
