/-
A replacement interface for the paired application. The test keeps the
original integrals. The conclusion is on the measurable history subtype.
No implication to the old all-exterior C12Bridge is assumed.
-/
import FH.Clip_NP_Inset_C13
import FH.Plus_Lcb
open MeasureTheory
noncomputable section
namespace FH.RiskH.NP.SimplePath
open FH.R6.CN
open FH.CN (ChT canB6_of priceThreshold priceReady)
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB 
open FHG hiding Fld C17

variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2)
def TestBridge (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, Part.C12On (pmC d J (Pm' D F q μ m) hor) (General.good g) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g
      ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1 (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl

def Paired (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, LCrS (Part.keep (pmC d J (Pm' D F q μ m) hor) (General.chosen g d J)) (Spn (M:=pmC d J (Pm' D F q μ m) hor) (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g
      ((cq cst F q).Rj q.R₀ k) (Part.pot (General.chosen g d J) (stB D b cst F q μ m d J hor g k).1) (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl (Clow + 1)


theorem Paired.test {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t : Fix3 → Thr}
    (h : Paired D b cst rk t) : TestBridge D b cst rk t := by
  intro A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J _ _ hor ed eJ hd hJ hl k hk
  exact (General.cover _ _ _ _ _).c12.mp
    (h A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J hor ed eJ hd hJ hl k hk).C12

variable {D : Local} {b : SBas D} {cst : CstF}
  {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr}

set_option maxHeartbeats 3000000 in

theorem of_test (hD : D.Good)
    (hcst : CstB6 FH.R6.CN.C40 D cst t1)
    (hch : ChT D b cst t3) (h12 : TestBridge D b cst rk t4) :
    ∃ t : Fix3 → Thr, Paired D b cst rk t := by
  obtain ⟨t2,h2⟩ := inpC (b:=b) hD hcst FH.SY.kerJ FH.SY.admJ
  obtain ⟨tc,hc⟩ := canB6_of hD hcst hch
  obtain ⟨Cv,_,h1⟩ := hcst
  refine ⟨fun F => (((t1 F).sup (t2 F)).sup ((tc F).sup (t4 F))).sup
    ⟨0,fun a b' r e => priceThreshold (cst F a b' r e),1,one_pos⟩,?_⟩
  intro A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J _ _ hor ed eJ hd hJ hl k hk
  obtain ⟨C4,h4,hcst⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1,c2,c3⟩,e1,_,_,_,_⟩,_⟩ := hcst q hq.left.left.left
  set c := cq cst F q
  have hc4 : 69984 * c.Cv ^ 2 ≤ c.C4 := by rw [c2,c3]; exact h4
  obtain ⟨r1,rs,rt,ro,hr⟩ := priceReady c1 hc4 hq.right.R.2
  have eR : ∀ j, c.Rj q.R₀ j = FHG.Rj F q j := fun j => by
    unfold Cst.Rj FHG.Rj
    rw [e1]
  let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
  have hv : s.Valid := by
    refine ⟨c1,r1,rs,rt,ro,show 0 ≤ A + 1 by positivity,g0,eR,hs,hr,?_,?_⟩
    · intro j p N _ _ hor hp
      exact h2 F hF hτ q hq.left.left.left hq.left.left.right μ m S j g hS hi hs g0 g1 p N hor
        hp.ed hp.eJ (by rw [← eR]; exact hp.hd) (by rw [← eR]; exact hp.hJ)
    · intro j p N _ _ hp
      exact hc F hF hτ q hq.left.right.left μ m j FHG.Fld.zero g g0 g1
        (cx_zero_le c1 r1 j) p N hp.ed hp.eJ (by rw [← eR]; exact hp.hd)
        (by rw [← eR]; exact hp.hJ)
  have hC : ∀ j ≤ k, General.Test s j := by
    intro j hj p N _ _ hor hp
    exact h12 A hA F hF hτ q hq.left.right.right hcl μ m S j g hS hi hs g0 g1 p N hor
      hp.ed hp.eJ (by rw [← eR]; exact hp.hd) (by rw [← eR]; exact hp.hJ)
      (fun l h => hl l (by omega)) j le_rfl
  have hper : s.Period i d J := ⟨ed,eJ,by rw [← eR] at hd; exact hd,by rw [← eR] at hJ; exact hJ⟩
  exact Inset.complete hv (fun j hj => hl j (hj.trans hk)) hC d J hor (hper.lower hv hk)

theorem paired_iff_test (hD : D.Good) (hcst : CstB6 FH.R6.CN.C40 D cst t1)
    (hch : ChT D b cst t3) :
    (∃ t, Paired D b cst rk t) ↔ ∃ t, TestBridge D b cst rk t :=
  ⟨fun ⟨t,h⟩ => ⟨t,h.test⟩,fun ⟨_,h⟩ => of_test hD hcst hch h⟩


end FH.RiskH.NP.SimplePath
#print axioms FH.RiskH.NP.SimplePath.paired_iff_test
