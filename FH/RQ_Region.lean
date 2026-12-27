/-
`C86P.region` from the restricted bridge. The scalar stage data at rate zero are
obtained on the retained histories (`General.chosen`: simple free clocks and no free
pin), a set of full measure for every law at rate zero. `Earlier` itself quantifies
over all histories and exteriors and is not obtained.
-/
import FH.Clip_NP_Cycle_Bridge
import FH.C86P_Region
import FH.CT_Chart
open MeasureTheory FH.C FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (CstLC)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
noncomputable section
namespace RQ
open FH Classical FH.RiskH FH.RiskH.NP.Part FH.RiskH.NP.Cycle FH.RiskH.NP.SimplePath

/-- `C86P.Physical.Earlier` on the retained histories -/
def EarlierT {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ A : ℝ) (N : ℕ) : Prop :=
  let F₀ := famC (F0B b ε P hor d J c.κ 0)
  let T := NP.General.chosen 0 d J
  ∀ i < N, CY.Single (NP.Cycle.dom T (CY.model d J P hor)) (CY.envelope ((d:ℝ)+J))
    (mGB d J) (moves (pmC d J P hor) T KiB) (Spn (M:=pmC d J P hor) F₀) (agrees (pmC d J P hor) T agB) (R6.CN.thin c A) R6.c5 R₀ i 0
    (stage c R₀ (fam T F₀) i).1 (stage c R₀ (fam T F₀) i).2

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {Cl : ℝ} {t1 t3 t4 : Fix3 → Thr}

set_option maxHeartbeats 2600000 in
theorem region (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1)
    (hLC : CstLC D cst t1) (h4 : NP.SimplePath.Paired D b cst rk t4)
    (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
      ∀ (μ m S : ℝ) (N d J : ℕ) [NeZero d] [NeZero J] (hor : Bool),
      1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m →
      Even d → Even J →
      (∀ i < N, 200 * FHG.Rj F q i ≤ d ∧ 200 * FHG.Rj F q i ≤ J) →
      (∀ i < N, CY.Assured rk (CY.source b cst) F q Cl μ m 0 i) →
      let P := Pm' D F q μ m
      let c := cq cst F q
      EarlierT b q.ε P hor d J c q.R₀ (Cl+1) N := by
  obtain ⟨t2,h2⟩ := R6.inpC (b := b) hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,h4',h1⟩ := h1 F hF hτ
  refine ⟨(((t1 F).sup (t2 F)).sup (t4 F)).sup
    ⟨0,fun a l r e => CY.minimum (Cl+1) (cst F a l r e),1,zero_lt_one⟩, ?_⟩
  intro q hq μ m S N d J _ _ hor hS hi hs ed eJ hsize hl P c
  unfold EarlierT
  intro F₀ T i hi'
  obtain ⟨⟨⟨c1,c2,c3⟩,eq,_,_,_,_⟩,_⟩ := h1 q hq.left.left.left
  have c4 : 69984*c.Cv^2 ≤ c.C4 := by rw [c2,c3]; exact h4'
  have r := CY.prepare (A:=Cl+1) (c:=c) (by positivity) c1 c4 hq.right.R.2
  have eR : c.Rj q.R₀ i = FHG.Rj F q i := by unfold Cst.Rj FHG.Rj; rw [eq]
  obtain ⟨hd,hJ⟩ := hsize i hi'
  obtain ⟨md,inp⟩ := h2 F hF hτ q hq.left.left.left hq.left.left.right
    μ m S i 0 hS hi hs le_rfl zero_le_one d J hor ed eJ hd hJ
  have lk := h4 Cl hCl F hF hτ q hq.left.right (hLC F hF hτ q hq.left.left.left)
    μ m S i 0 hS hi hs le_rfl zero_le_one d J hor ed eJ hd hJ
    (fun l h => FH.R5.lc2_of (hl l (h.trans_lt hi')))
  have per : 200*c.Rj q.R₀ i ≤ (pmC d J P hor).per := by
    change _ ≤ min (d:ℝ) (J:ℝ)
    rw [eR]
    exact le_min hd hJ
  have hy : ‖(0 : C.Fld)‖ ≤ (R6.CN.thin c (Cl+1)).del q.R₀ (i+1) := by
    rw [← R6.CN.cx_zero]
    exact R6.CN.cx_zero_le r.ctl.hc r.ctl.r1 _
  have v : NP.Cycle.Input (CY.model d J P hor) (NP.General.chosen 0 d J) (NP.General.good 0) (mGB d J) KiB agB
      (Cl+1) c q.R₀ (famC (F0B b q.ε P hor d J c.κ 0)) i :=
    ⟨r,NP.General.cover _ _ _ _ _,NP.General.localK _ _ _ false,NP.Inset.localizer _ _ _ false,md,inp,
      fun X G h => R6.spn_bal hD b q.ε P hor c.κ 0 X G h,per,lk⟩
  exact v.single hy (by rw [eR]; linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) J])
    (C86P.Physical.volume P hor d J)

/-- the same from the field `lcb` in its corrected form -/
theorem region_of_test (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1)
    (hLC : CstLC D cst t1) (h4 : NP.SimplePath.TestBridge D b cst rk t4)
    (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
      ∀ (μ m S : ℝ) (N d J : ℕ) [NeZero d] [NeZero J] (hor : Bool),
      1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m →
      Even d → Even J →
      (∀ i < N, 200 * FHG.Rj F q i ≤ d ∧ 200 * FHG.Rj F q i ≤ J) →
      (∀ i < N, CY.Assured rk (CY.source b cst) F q Cl μ m 0 i) →
      EarlierT b q.ε (Pm' D F q μ m) hor d J (cq cst F q) q.R₀ (Cl+1) N := by
  obtain ⟨_,h3⟩ := FH.CT.cht hD b cst
  obtain ⟨_,h⟩ := NP.SimplePath.of_test hD h1 h3 h4
  exact region hD h1 hLC h hCl hF hτ
end RQ
#print axioms RQ.region
#print axioms RQ.region_of_test
