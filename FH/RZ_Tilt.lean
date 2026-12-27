/-
FH.RZ_Tilt: FH.TR9_Tilt from the restricted bridge (no exterior with a free pin at g = 0). Original text: for `1 ≤ J(d)`: the majorant from (C25) and, without (C25), the equality of the masses at every small field (`tilt2`). No axioms, no `sorry`.
-/
import FH.CY_HTilt
import FH.RZ_Feed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
open FH.R6 FH.C FH.HI FH.PA
open FH.R6.CN
open FH.CN (ChT CstLC LCbrS canB6_of priceThreshold priceReady)
open FH.PB (Spn F0B)
open FHG (Fix3 Par Thr Jd Rj G11 TorOk InI)
open FHGR.U (Adm3)

variable [FHGR.U.Item3]

set_option maxHeartbeats 3000000 in
/-- `FH.CY.GT.tilt_major` with the two conclusions separated: the equality of the masses needs no (C25). The proof is that of `tilt_major`. -/
theorem tilt2 {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule}
    {t1 t3 t4 t5 : Fix3 → Thr} (hcst : CstB6 FH.R6.CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (hch : ChT D b cst t3) (hlc : FH.RiskH.NP.SimplePath.Paired D b cst rk t4) (hS : NeedShift D b cst t5)
    (A : ℝ) (hA : 0 < A) :
    ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ →
    ∀ q : Par, q.Ok F (t F) → ∀ (μ m : ℝ) (d J : ℕ) [NeZero d] [NeZero J], 2 ≤ d → 200*F.rh*Real.log (2+d)^F.M ≤ d →
    TorOk F d J → InI (FH.P.modelP0 D) F q d μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m →
    1 ≤ Jd F q d → ∀ (g : ℝ) (y : FHG.Fld), 0 ≤ g → g ≤ 1 → SmallField y → ‖FH.W.cx y‖ ≤ (thin (cq cst F q) (A+1)).del q.R₀ (Jd F q d) →
    (∀ i < Jd F q d, FHGR.U.LC rk (FH.P.modelP D (prefB D b cst)) F q μ m i g (q.Λ+1) 1 A) →
    let P := Pm' D F q μ m
    let c := cq cst F q
    let U := (stB D b cst F q μ m d J y.hor g (Jd F q d)).1
    let Z := FHG.Zper P g y (prefB D b cst F q μ m (Jd F q d) y g) d J
    (FHGR.U.C25 rk P (FHG.Hof g) g y (prefB D b cst F q μ m (Jd F q d) y g)
      q.r₀ (Rj F q (Jd F q d-1)) (q.Λ+1) 1 d J →
    FH.HY.Maj (pmC d J P y.hor) (Spn (famC (F0B b q.ε P y.hor d J c.κ g))) g
      (expr P y.hor y U) Z c.r₀ (c.Rj q.R₀ (Jd F q d-1)) c.Ccl c.ccl) ∧
    (∫⁻ ω, ‖expr P y.hor y U ω ∅‖ₑ ∂FH.PB.muB P J g ∅) = Z := by
  classical
  obtain ⟨t2,h2⟩ := inpC (b:=b) hD hcst FH.SY.kerJ FH.SY.admJ
  obtain ⟨tc,hc⟩ := canB6_of hD hcst hch
  obtain ⟨tp,hp⟩ := (⟨t4,hlc⟩ : ∃ t, FH.RiskH.NP.SimplePath.Paired D b cst rk t)
  obtain ⟨Cv,_,h1⟩ := hcst
  refine ⟨fun F => (((t1 F).sup (t2 F)).sup ((tc F).sup (tp F))).sup
    ((t5 F).sup (tiltThr cst A F)),?_⟩
  intro F hF hτ q hq μ m d J _ _ d2 r3 htor hi hs hj g y g0 g1 hsf hyd hl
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
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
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
  have prev : ∀ j < K, FH.RiskH.NP.General.Good s j := by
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
  have hm := stage_meas hv hper y.hor prev hsf.1 rfl
  have pl := stage_plan hv hper y.hor prev hyd b2
  dsimp only
  rw [show (cq cst F q).r₀ = q.r₀ from er,
    show (cq cst F q).Rj q.R₀ (K-1) = Rj F q (K-1) from eR _]
  exact ⟨fun h25 => (stage_price (s:=s) hv hper y.hor prev hD d2 hsf rfl
    hyd b2 hthin hen hΛ (show q.Λ+1+1 ≤ c.Ccl by linarith [hcl.1]) hcl.2.1 h25 hr3 hgap).1,
    ambient_free d2 g0 hsf rfl hm (pl.no_edges hthin (exposed_clipped hen))⟩

#print axioms tilt2
end FH.RZ.GT
