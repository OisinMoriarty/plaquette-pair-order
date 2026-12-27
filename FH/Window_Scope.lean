/-
Collect the actual order 0.5 for the local bridge. Its threshold is
independent of the lower-bound constant and the generation number.
-/
import FH.Window_Stages
import FH.Plus_Lcb
open MeasureTheory FH.C FH.PA FH.R6 FH.R6.CN FH.HI
open FH.PB hiding stB prefB prefTB mkS mrX valB
open FHG hiding Fld C17
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open Classical
open FHGR.U (Adm3)
open FH.RiskH.Tests
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF}
  {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr}

def Scope (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop :=
  ∀ A > 0, ∀ rk F, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) →
    ∀ μ m S g, 1 ≤ S → InI (FH.P.modelP0 D) F q S μ →
      Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 →
    let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
    s.Valid ∧ Scales s

omit [FHGR.U.Item3] in
theorem radius {F : Fix3} {q : Par} {t : Thr} (hq : q.Ok F t) (h : 4 ≤ q.Df) :
    0 ≤ q.Λ ∧ 3000 ≤ q.r₀ := by
  have hΛ : 40 ≤ q.Λ :=
    calc
      _ ≤ (4 : ℝ) ^ 4 := by norm_num
      _ ≤ q.Df ^ 4 := pow_le_pow_left₀ (by norm_num) h _
      _ ≤ _ := hq.Λ
  exact ⟨by linarith,le_trans (by nlinarith : 3000 ≤ 2 * q.Λ ^ 2 + 1)
    ((Real.add_one_le_exp _).trans hq.r)⟩

set_option maxHeartbeats 3000000 in
theorem scope (hD : D.Good)
    (hcst : CstB6 FH.R6.CN.C40 D cst t1)
    (hch : FH.CN.ChT D b cst t3) :
    ∃ t : Fix3 → Thr, Scope D b cst t := by
  obtain ⟨t2,h2⟩ := inpC (b:=b) hD hcst FH.SY.kerJ FH.SY.admJ
  obtain ⟨tc,ht⟩ := FH.CN.canB6_of hD hcst hch
  obtain ⟨Cv,_,h1⟩ := hcst
  refine ⟨fun F => (((t1 F).sup (t2 F)).sup (tc F)).sup
    ⟨4,fun a b' r e => FH.CN.priceThreshold (cst F a b' r e),1,one_pos⟩,?_⟩
  intro A hA rk F hF hτ q hq hcl μ m S g hS hi hs g0 g1
  obtain ⟨C4,h4,hcst⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1,c2,c3⟩,e1,_,_,er,_⟩,_⟩ := hcst q hq.left.left.left
  set c := cq cst F q
  have hc4 : 69984 * c.Cv ^ 2 ≤ c.C4 := by rw [c2,c3]; exact h4
  obtain ⟨r1,rs,rt,ro,hr⟩ := FH.CN.priceReady c1 hc4 hq.right.R.2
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
      exact ht F hF hτ q hq.left.right μ m j FHG.Fld.zero g g0 g1
        (cx_zero_le c1 r1 j) p N hp.ed hp.eJ (by rw [← eR]; exact hp.hd)
        (by rw [← eR]; exact hp.hJ)
  obtain ⟨hΛ,hq0⟩ := radius hq hq.right.Df.1
  have hK : (2:ℝ) ≤ F.X.P₀.K := by
    exact_mod_cast (show (2 : ℕ) ≤ F.X.P₀.K from
      (by norm_num : (2:ℕ) ≤ 256).trans hF.ok.x.kk.2.1)
  exact ⟨hv,hΛ,hcl.1,hcl.2.1,hq0.trans er.ge,er.ge,hK,hcl.2.2⟩
end FH.RiskH.Window
#print axioms FH.RiskH.Window.scope
