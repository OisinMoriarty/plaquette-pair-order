/-
All-stage C13 of the repaired LCbrS. The only residual field from that bridge is C12.
The threshold is chosen before Clow and uses the original order of parameters.
-/
import FH.Plus_Induction
import FH.CN_All
open MeasureTheory
noncomputable section
namespace FH.CN
open FH.C FH.HI FH.PA FH.R6 FH.R6.CN Classical
open FHG (Fix3 Par Thr)

def priceThreshold (c : Cst) : ℝ :=
  if h : c.Ok ∧ 69984 * c.Cv ^ 2 ≤ c.C4 then
    max (uniform_pre c5 14 h.1 h.2).choose
      (max 128 (max (4 * c.C4 * c.Cv) (80 * charge c * c.C4)))
  else 0

theorem priceReady {c : Cst} {R₀ : ℝ} (hc : c.Ok) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4)
    (h : priceThreshold c ≤ R₀) :
    1 ≤ R₀ ∧ 128 ≤ R₀ ∧ 4 * c.C4 * c.Cv ≤ R₀ ∧ 80 * charge c * c.C4 ≤ R₀ ∧
      Ready c c5 14 R₀ := by
  rw [priceThreshold,dif_pos ⟨hc,h4⟩] at h
  simp only [max_le_iff] at h
  obtain ⟨h1,hr⟩ := (uniform_pre c5 14 hc h4).choose_spec
  exact ⟨h1.trans h.1,h.2.1,h.2.2.1,h.2.2.2,hr R₀ h.1⟩

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF}
  {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr}

set_option maxHeartbeats 3000000 in
/-- The numerical C13 bound and zero-net implication follow from C12, LC2 and the
already shared chart and constants. The right hand side is literally LCbrS. -/
theorem lcb_of_c12 (hD : D.Good)
    (hcst : CstB6 FH.R6.CN.C40 D cst t1)
    (hch : ChT D b cst t3) (h12 : C12Bridge D b cst rk t4) :
    ∃ t : Fix3 → Thr, LCbrS D b cst rk t := by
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
  have hC : ∀ j ≤ k, s.C12 j := by
    intro j hj p N _ _ hor hp
    exact h12 A hA F hF hτ q hq.left.right.right hcl μ m S j g hS hi hs g0 g1 p N hor
      hp.ed hp.eJ (by rw [← eR]; exact hp.hd) (by rw [← eR]; exact hp.hJ)
      (fun l h => hl l (by omega)) j le_rfl
  have hper : s.Period i d J := ⟨ed,eJ,by rw [← eR] at hd; exact hd,by rw [← eR] at hJ; exact hJ⟩
  exact hv.all (fun j hj => hl j (hj.trans hk)) hC d J hor (hper.lower hv hk)

theorem lcb_iff_c12 (hD : D.Good) (hcst : CstB6 FH.R6.CN.C40 D cst t1)
    (hch : ChT D b cst t3) :
    (∃ t, LCbrS D b cst rk t) ↔ ∃ t, C12Bridge D b cst rk t :=
  ⟨fun ⟨t,h⟩ => ⟨t,h.c12⟩,fun ⟨_,h⟩ => lcb_of_c12 hD hcst hch h⟩

end FH.CN
#print axioms FH.CN.lcb_of_c12
#print axioms FH.CN.lcb_iff_c12

