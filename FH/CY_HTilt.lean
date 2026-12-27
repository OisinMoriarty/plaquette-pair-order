/-
The majorant for the actual prefix at every rate of (G11) and every field |y| ≤ C_y d^(-γ),
when the prefix has at least one stage. The threshold d0 precedes q, as in TraceB.
-/
import FH.CY_NeedShift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.R6 FH.C FH.HI FH.PA
open FH.R6.CN
open FH.CN (ChT CstLC LCbrS canB6_of priceThreshold priceReady)
open FH.PB (Spn F0B)
open FHG (Fix3 Par Thr Jd Rj G11 TorOk InI)
open FHGR.U (Adm3)
open FH.RiskH.SimplePath (of_test)

/-- all requirements on d; the field bound has the form needed for the disc of the top stage -/
theorem tilt_room (F : Fix3) (hF : F.Ok) (Cy : ℝ) (hC : 0 < Cy) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      Cy*(d:ℝ)^(-F.γ) ≤ 1/6 ∧ 2*(d:ℝ)^(-F.γ) ≤ 1 ∧
      200*F.rh*Real.log (2+d)^F.M ≤ d ∧
      Cy*(d:ℝ)^(-F.γ)*(Real.log (2+d)^F.M)^11 ≤ 1 := by
  have γ0 : 0 < F.γ := hF.gpos
  have hρ : 0 < F.rh := by linarith [hF.s.2.1]
  have e1 := FH.C.log_small F.M (show (0:ℝ) < 1/2 by norm_num)
  have e2 := FH.C.log_small F.M (show (0:ℝ) < F.γ/22 by positivity)
  have e3 := (tendsto_rpow_atTop (show (0:ℝ) < F.γ/2 by positivity)).eventually_ge_atTop
    (6*Cy+2)
  obtain ⟨r,hr⟩ := eventually_atTop.1
    ((e1.and e2).and (e3.and (eventually_ge_atTop (max 1 ((100*F.rh)^2)))))
  refine ⟨max 2 ⌈r⌉₊,le_max_left _ _,fun d hd => ?_⟩
  have hd' : r ≤ d := (Nat.le_ceil r).trans (by exact_mod_cast (le_max_right _ _).trans hd)
  obtain ⟨⟨a1,a2⟩,a3,a4⟩ := hr d hd'
  have d1 : (1:ℝ) ≤ d := (le_max_left _ _).trans a4
  have dp : (0:ℝ) < d := by linarith
  set A : ℝ := (d:ℝ)^(F.γ/2) with hA
  have A2 : 2 ≤ A := by linarith
  have hAA : (d:ℝ)^(-F.γ) = (A*A)⁻¹ := by
    rw [hA,← Real.rpow_add dp,← Real.rpow_neg dp.le]
    congr 1
    ring
  have l0 : 0 ≤ Real.log (2+(d:ℝ))^F.M :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hinv : (A*A)⁻¹*(A*A) = 1 := inv_mul_cancel₀ (by positivity)
  have i0 : 0 < (A*A)⁻¹ := by positivity
  rw [hAA]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← Real.sqrt_eq_rpow] at a1
    have hq : 100*F.rh ≤ Real.sqrt d :=
      (Real.le_sqrt (by positivity) dp.le).mpr ((le_max_right _ _).trans a4)
    have he := Real.mul_self_sqrt dp.le
    calc
      200*F.rh*Real.log (2+d)^F.M = 100*F.rh*(2*Real.log (2+d)^F.M) := by ring
      _ ≤ 100*F.rh*Real.sqrt d := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ ≤ Real.sqrt d*Real.sqrt d := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
      _ = d := he
  · have b : (Real.log (2+(d:ℝ))^F.M)^11 ≤ A := by
      have h := pow_le_pow_left₀ l0 (by linarith : Real.log (2+(d:ℝ))^F.M ≤ (d:ℝ)^(F.γ/22)) 11
      refine h.trans (le_of_eq ?_)
      rw [hA,← Real.rpow_natCast,← Real.rpow_mul dp.le]
      congr 1
      push_cast
      ring
    rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_one (by positivity)]
    calc
      Cy*(Real.log (2+(d:ℝ))^F.M)^11 ≤ Cy*A := mul_le_mul_of_nonneg_left b hC.le
      _ ≤ A*A := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

variable [FHGR.U.Item3]

def tiltThr (cst : CstF) (A : ℝ) : Fix3 → Thr := fun F =>
  ⟨10,fun a b r' e => max (max (priceThreshold (cst F a b r' e)) (28672*(cst F a b r' e).C4))
    (max (4096*charge (cst F a b r' e)*(cst F a b r' e).C4)
      (1/(thin (cst F a b r' e) (A+1)).cs)),1,one_pos⟩

set_option maxHeartbeats 3000000 in
/-- **Majorant at nonzero tilt.** The hypotheses on LC and C25 are those of TraceB at (g,y). -/
theorem tilt_major {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule}
    {t1 t3 t4 t5 : Fix3 → Thr} (hcst : CstB6 FH.R6.CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (hch : ChT D b cst t3) (hlc : LCbrS D b cst rk t4) (hS : NeedShift D b cst t5)
    (A : ℝ) (hA : 0 < A) :
    ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ Cy > 0, ∃ d0 : ℕ,
    ∀ q : Par, q.Ok F (t F) → ∀ (μ m : ℝ) (d J : ℕ) [NeZero d] [NeZero J], d0 ≤ d →
    TorOk F d J → InI (FH.P.modelP0 D) F q d μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m →
    1 ≤ Jd F q d → ∀ (g : ℝ) (y : FHG.Fld), G11 F d g → y.nm ≤ Cy*(d:ℝ)^(-F.γ) →
    (∀ i < Jd F q d, FHGR.U.LC rk (FH.P.modelP D (prefB D b cst)) F q μ m i g (q.Λ+1) 1 A) →
    FHGR.U.C25 rk (Pm' D F q μ m) (FHG.Hof g) g y (prefB D b cst F q μ m (Jd F q d) y g)
      q.r₀ (Rj F q (Jd F q d-1)) (q.Λ+1) 1 d J →
    let P := Pm' D F q μ m
    let c := cq cst F q
    let U := (stB D b cst F q μ m d J y.hor g (Jd F q d)).1
    let Z := FHG.Zper P g y (prefB D b cst F q μ m (Jd F q d) y g) d J
    FH.HY.Maj (pmC d J P y.hor) (Spn (famC (F0B b q.ε P y.hor d J c.κ g))) g
      (expr P y.hor y U) Z c.r₀ (c.Rj q.R₀ (Jd F q d-1)) c.Ccl c.ccl ∧
    (∫⁻ ω, ‖expr P y.hor y U ω ∅‖ₑ ∂FH.PB.muB P J g ∅) = Z := by
  classical
  obtain ⟨t2,h2⟩ := inpC (b:=b) hD hcst FH.SY.kerJ FH.SY.admJ
  obtain ⟨tc,hc⟩ := canB6_of hD hcst hch
  obtain ⟨tp,hp⟩ := of_test hD hcst hch (test_of hlc)
  obtain ⟨Cv,_,h1⟩ := hcst
  refine ⟨fun F => (((t1 F).sup (t2 F)).sup ((tc F).sup (tp F))).sup
    ((t5 F).sup (tiltThr cst A F)),?_⟩
  intro F hF hτ Cy hCy
  obtain ⟨d0,h20,hroom⟩ := tilt_room F hF.ok Cy hCy
  refine ⟨d0,?_⟩
  intro q hq μ m d J _ _ hd htor hi hs hj g y hg hy hl h25
  obtain ⟨r1,r2,r3,r4⟩ := hroom d hd
  obtain ⟨C4,h4,h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1,c2,c3⟩,e1,_,_,er,_⟩,_⟩ := h1 q hq.left.left.left
  have hcl := hLC F hF hτ q hq.left.left.left
  set c := cq cst F q with hcdef
  have hbig := hq.right.right.R.2
  change max (max (priceThreshold c) (28672*c.C4))
    (max (4096*charge c*c.C4) (1/(thin c (A+1)).cs)) ≤ q.R₀ at hbig
  simp only [max_le_iff] at hbig
  obtain ⟨⟨b1,b2⟩,b3,b4⟩ := hbig
  have hc4 : 69984*c.Cv^2 ≤ c.C4 := by rw [c2,c3]; exact h4
  obtain ⟨R1,rs,rt,ro,hready⟩ := priceReady c1 hc4 b1
  have eR : ∀ j, c.Rj q.R₀ j = Rj F q j := fun j => by
    unfold Cst.Rj FHG.Rj
    rw [e1]
  obtain ⟨ed,eJ,dJ,_⟩ := htor
  have dJ' : (d:ℝ) ≤ J := by exact_mod_cast dJ
  have d2 : 2 ≤ d := h20.trans hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have g0 : 0 ≤ g := (Real.exp_pos _).le.trans hg.1
  have g1 : g ≤ 1 := hg.2.trans r2
  set K := Jd F q d with hK
  have hlog : Rj F q (K-1) ≤ Real.log (2+d)^F.M :=
    FHGR.Rj_lt (F:=F) (q:=q) (d:=(d:ℝ)) (show K-1 < Jd F q d by omega)
  have hρ : 1 < F.rh := hF.ok.s.2.1
  have hstep : Rj F q K = F.rh*Rj F q (K-1) := by
    unfold FHG.Rj
    rw [show F.rh^K = F.rh^((K-1)+1) by rw [Nat.sub_add_cancel hj],pow_succ]
    ring
  have hsize : 200*Rj F q K ≤ d := by
    rw [hstep]
    calc
      200*(F.rh*Rj F q (K-1)) = 200*F.rh*Rj F q (K-1) := by ring
      _ ≤ 200*F.rh*Real.log (2+d)^F.M := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ d := r3
  have hRge : q.R₀ ≤ Rj F q (K-1) := FHGR.Rj_ge hF.ok (by linarith) _
  have hcA := thin_ok (A:=A+1) c1 (by linarith)
  have hcs : 0 < (thin c (A+1)).cs := hcA.s.1
  have hyd : ‖FH.W.cx y‖ ≤ (thin c (A+1)).del q.R₀ K := by
    refine (FHGR.U.R3.cx_le y).trans (hy.trans ?_)
    obtain ⟨j,hjj⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
    have hd' : (thin c (A+1)).del q.R₀ K = (thin c (A+1)).cs/(Rj F q (K-1))^10 := by
      rw [hjj,Nat.add_sub_cancel,← eR]
      rfl
    rw [hd']
    set R := Rj F q (K-1)
    have R0 : 0 < R := by linarith
    have z : 1 ≤ (thin c (A+1)).cs*R := by
      rw [div_le_iff₀ hcs] at b4
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have y0 : 0 ≤ Cy*(d:ℝ)^(-F.γ) := by positivity
    have hR11 : Cy*(d:ℝ)^(-F.γ)*R^11 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R0.le hlog 11) y0).trans r4
    have : Cy*(d:ℝ)^(-F.γ)*R^10*R ≤ (thin c (A+1)).cs*R := by
      calc
        _ = Cy*(d:ℝ)^(-F.γ)*R^11 := by ring
        _ ≤ _ := hR11.trans z
    exact le_of_mul_le_mul_right this R0
  let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
  have hv : s.Valid := by
    refine ⟨c1,R1,rs,rt,ro,show 0 ≤ A+1 by positivity,g0,eR,hs,hready,?_,?_⟩
    · intro j p N _ _ hor hp'
      exact h2 F hF hτ q hq.left.left.left hq.left.left.right μ m d j g d1 hi hs g0
        g1 p N hor hp'.ed hp'.eJ (by rw [← eR]; exact hp'.hd) (by rw [← eR]; exact hp'.hJ)
    · intro j p N _ _ hp'
      exact hc F hF hτ q hq.left.right.left μ m j FHG.Fld.zero g g0 g1
        (cx_zero_le c1 R1 j) p N hp'.ed hp'.eJ (by rw [← eR]; exact hp'.hd)
        (by rw [← eR]; exact hp'.hJ)
  have hper : s.Period K d J := ⟨ed,eJ,by change 200*c.Rj q.R₀ _ ≤ _; rw [eR]; exact hsize,
    by change 200*c.Rj q.R₀ _ ≤ _; rw [eR]; exact hsize.trans dJ'⟩
  have prev : ∀ j < K, FH.RiskH.General.Good s j := by
    intro j hjk p N _ _ hor hp'
    exact hp A hA F hF hτ q hq.left.right.right hcl μ m d j g d1 hi hs g0 g1 p N hor
      hp'.ed hp'.eJ (by rw [← eR]; exact hp'.hd) (by rw [← eR]; exact hp'.hJ)
      (fun l h => FH.R5.lc2_of (hl l (by omega))) j le_rfl
  have hdel (i : ℕ) (hi' : i ≤ K) : ‖FH.W.cx y‖ ≤ c.del q.R₀ i :=
    (hyd.trans (del_mon hcA R1 hi')).trans (wide c1 (by linarith))
  have hrep : Repeatable s y K := by
    intro j hjk p N _ _ hp'
    exact hc F hF hτ q hq.left.right.left μ m j y g g0 g1 (hdel j hjk)
      p N hp'.ed hp'.eJ (by rw [← eR]; exact hp'.hd) (by rw [← eR]; exact hp'.hJ)
  have hthin := thin_through hv prev hyd hrep b3 d J
  have hen := hS F hF hτ q hq.right.left μ m K y g g0 g1 (hdel K le_rfl) d J ed eJ hsize
    (hsize.trans dJ')
  have hr3 := flag_large hq hq.right.right.Df.1
  have hΛ : 0 ≤ q.Λ+1 := by
    have : 0 ≤ q.Λ := (by positivity : (0:ℝ) ≤ q.Df^4).trans hq.Λ
    linarith
  have hgap : 200*Rj F q (K-1) ≤ min (d:ℝ) J := by
    have : Rj F q (K-1) ≤ Rj F q K := by rw [hstep]; nlinarith
    rw [le_min_iff]
    constructor <;> linarith
  have fin := stage_price (s:=s) hv hper y.hor prev hD d2 (smallField (hy.trans r1)) rfl
    hyd b2 hthin hen hΛ (show q.Λ+1+1 ≤ c.Ccl by linarith [hcl.1]) hcl.2.1 h25 hr3 hgap
  dsimp only
  rw [show (cq cst F q).r₀ = q.r₀ from er,
    show (cq cst F q).Rj q.R₀ (K-1) = Rj F q (K-1) from eR _]
  exact fin

#print axioms tilt_room
#print axioms tilt_major
end FH.CY.GT
