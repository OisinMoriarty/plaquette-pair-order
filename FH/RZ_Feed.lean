/-
FH/CY_HFeed (topL_of) from the restricted bridge: exteriors without a free pin at g = 0 suffice.
-/
import FH.CY_HFeed
import FH.RZ_RThin
import FH.Clip_NP_Inset_Bridge
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
open FH.R6.CN
open FH.CN (ChT CstLC canB6_of priceThreshold priceReady)
open FH.R6 FH.C FH.HI FH.PA FH.HY
open FH.PB (Spn F0B)
open FHG (Fix3 Par Thr Jd InI)
variable [FHGR.U.Item3]
open FHGR.U (Adm3)
variable {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 tE : Fix3 → Thr}

set_option maxHeartbeats 3000000 in
theorem topL_of (hD : D.Good) (hcst : CstB6 FH.R6.CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (hch : ChT D b cst t3) (hlc : FH.RiskH.NP.SimplePath.Paired D b cst rk t4) (hE : Energy D b cst tE)
    (A : ℝ) (hA : 0 < A) : ∃ t : Fix3 → Thr, TopBrL D b cst rk A t := by
  classical
  obtain ⟨t2,h2⟩ := inpC (b:=b) hD hcst FH.SY.kerJ FH.SY.admJ
  obtain ⟨tc,hc⟩ := canB6_of hD hcst hch
  obtain ⟨tp,hp⟩ := (⟨t4,hlc⟩ : ∃ t, FH.RiskH.NP.SimplePath.Paired D b cst rk t)
  obtain ⟨tb,hb⟩ := FH.HX.Ex.prm_bd hD (prefB D b cst)
  obtain ⟨Cv,_,h1⟩ := hcst
  have hr (F : Fix3) : ∃ r : ℝ, F.Ok → ∀ (q : Par) (L : ℕ), 1 ≤ q.R₀ → r ≤ q.R₀ →
      1 ≤ Jd F q L → 200*FHG.Rj F q (Jd F q L-1) ≤ L → 200*FHG.Rj F q (Jd F q L) ≤ L := by
    by_cases h : F.Ok
    · obtain ⟨r,hr⟩ := top_room F h
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h' => absurd h' h⟩
  choose r hr using hr
  have hx (F : Fix3) : ∃ t : Thr, F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F t → ∀ μ : ℝ, |μ| ≤ 1 →
      ∀ (m : ℝ) (k : ℕ) (g : ℝ) (y y' : FHG.Fld), FH.W.cx y = 0 → FH.W.cx y' = 0 →
        prefB D b cst F q μ m k y g = prefB D b cst F q μ m k y' g := by
    by_cases h : F.X.P₀.τ = D.τ
    · obtain ⟨t,ht⟩ := FH.RiskH.Axis.prefix_zero hD b cst F h
      exact ⟨t,fun _ => ht⟩
    · exact ⟨feedThr cst F 0,fun h' => absurd h' h⟩
  choose tx hx using hx
  refine ⟨fun F => (((t1 F).sup (t2 F)).sup ((tc F).sup (tp F))).sup
    ((((tE F).sup (tx F)).sup tb).sup (feedThr cst F (r F))),?_⟩
  intro F hF hτ q hq μ m L _ ev hi hs hj hL hl htop J _ hdiv hor
  obtain ⟨C4,h4,hcst⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1,c2,c3⟩,e1,_,_,er,_⟩,_⟩ := hcst q hq.left.left.left
  have hcl := hLC F hF hτ q hq.left.left.left
  set c := cq cst F q with hcdef
  have hbig := hq.right.right.R.2
  change max (max (priceThreshold c) (28672*c.C4))
    (max (4096*charge c*c.C4) (max (r F) 1)) ≤ q.R₀ at hbig
  simp only [max_le_iff] at hbig
  obtain ⟨⟨b1,b2⟩,b3,b4,_⟩ := hbig
  have hc4 : 69984 * c.Cv ^ 2 ≤ c.C4 := by rw [c2,c3]; exact h4
  obtain ⟨r1,rs,rt,ro,hready⟩ := priceReady c1 hc4 b1
  have eR : ∀ j, c.Rj q.R₀ j = FHG.Rj F q j := fun j => by
    unfold Cst.Rj FHG.Rj
    rw [e1]
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n:=L)
  have hμ : |μ| ≤ 1 := by
    obtain ⟨_,_,hm,_⟩ := hb F hF q hq.right.left.right L μ m L1 hi hs
    have e := hq.e0.2.1
    have hΛ : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
    have : Real.exp (-(4*q.Λ^2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
    have h1 := Real.add_one_le_exp (1:ℝ)
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos (-1:ℝ)
    nlinarith
  let s : Data := ⟨D,b,cst,F,q,μ,m,0,A,rk⟩
  have hv : s.Valid := by
    refine ⟨c1,r1,rs,rt,ro,show 0 ≤ A + 1 by positivity,le_rfl,eR,hs,hready,?_,?_⟩
    · intro j p N _ _ hor hp
      exact h2 F hF hτ q hq.left.left.left hq.left.left.right μ m L j 0 L1 hi hs le_rfl
        zero_le_one p N hor hp.ed hp.eJ (by rw [← eR]; exact hp.hd) (by rw [← eR]; exact hp.hJ)
    · intro j p N _ _ hp
      exact hc F hF hτ q hq.left.right.left μ m j FHG.Fld.zero 0 le_rfl zero_le_one
        (cx_zero_le c1 r1 j) p N hp.ed hp.eJ (by rw [← eR]; exact hp.hd)
        (by rw [← eR]; exact hp.hJ)
  have hLJ : L ≤ J := by
    obtain ⟨k,rfl⟩ := hdiv
    have : k ≠ 0 := by rintro rfl; exact (NeZero.ne (2*L*0)) (by simp)
    have := Nat.pos_of_ne_zero this
    nlinarith
  have eJ : Even J := by
    obtain ⟨k,rfl⟩ := hdiv
    exact ⟨L*k,by ring⟩
  have LJ : (L:ℝ) ≤ J := by exact_mod_cast hLJ
  have hsize := hr F hF.ok q L r1 b4 hj hL
  have hper : s.Period (Jd F q L) L J := ⟨ev,eJ,by change 200*c.Rj q.R₀ _ ≤ _; rw [eR]; exact hsize,
    by change 200*c.Rj q.R₀ _ ≤ _; rw [eR]; exact hsize.trans LJ⟩
  have prev : ∀ j < Jd F q L, FH.RiskH.NP.General.Good s j := by
    intro j hjk p N _ _ hor hp'
    exact hp A hA F hF hτ q hq.left.right.right hcl μ m L j 0 L1 hi hs le_rfl zero_le_one p N hor
      hp'.ed hp'.eJ (by rw [← eR]; exact hp'.hd) (by rw [← eR]; exact hp'.hJ)
      (fun l h => hl l (by omega)) j le_rfl
  have hrep : Repeatable s (zeroAxis hor) (Jd F q L) := by
    intro j _ p N _ _ hp'
    exact hc F hF hτ q hq.left.right.left μ m j (zeroAxis hor) 0 le_rfl zero_le_one
      (by rw [zero_cx]; simpa only [FH.R6.CN.cx_zero] using cx_zero_le c1 r1 j)
      p N hp'.ed hp'.eJ (by rw [← eR]; exact hp'.hd) (by rw [← eR]; exact hp'.hJ)
  have hz : ‖FH.W.cx (zeroAxis hor)‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ (Jd F q L) := by
    rw [zero_cx]
    exact (by simpa only [FH.R6.CN.cx_zero] using
      (cx_zero_le (thin_ok hv.hc hv.hA) hv.h1 (Jd F q L)))
  have hthin := thin_through hv prev hz hrep b3 L J
  have hen := hE F hF hτ q hq.right.left.left.left μ m (Jd F q L) L J hor ev eJ hsize (hsize.trans LJ)
  have hax : prefB D b cst F q μ m (Jd F q L) FHG.Fld.zero 0 =
      prefB D b cst F q μ m (Jd F q L) (zeroAxis hor) 0 :=
    hx F hτ q hq.right.left.left.right μ hμ m _ 0 _ _ FH.R6.CN.cx_zero (zero_cx hor)
  have h25 : FHGR.U.C25 rk (Pm' D F q μ m) (FHG.Hof 0) 0 (zeroAxis hor)
      (prefB D b cst F q μ m (Jd F q L) (zeroAxis hor) 0) q.r₀ (FHG.Rj F q (Jd F q L-1))
      q.Λ 1 L J := by
    have a := same_axis hor (htop J hdiv (NeZero.pos J))
    unfold FHG.topR FHG.Pref at a
    rw [if_neg (by omega),FH.P.modelP_pref hs,hax] at a
    have hH : FHG.Hof 0 = ⊤ := by simp [FHG.Hof]
    rw [hH]
    exact a
  have hr3 := flag_large hq hq.right.right.Df.1
  have hΛ : 0 ≤ q.Λ := (by positivity : (0:ℝ) ≤ q.Df^4).trans hq.Λ
  have hd2 : 2 ≤ L := by
    have : L ≠ 0 := NeZero.ne L
    obtain ⟨k,hk⟩ := ev
    omega
  have fin := stage_top (s:=s) hv hper hor prev hD hd2 b2 hthin hen hΛ
    (show q.Λ+1 ≤ c.Ccl by linarith [hcl.1]) hcl.2.1 h25 hr3
    (by rw [le_min_iff]; exact ⟨hL,hL.trans LJ⟩)
  rw [er,eR]
  exact fin

#print axioms topL_of
end FH.RZ.GT
