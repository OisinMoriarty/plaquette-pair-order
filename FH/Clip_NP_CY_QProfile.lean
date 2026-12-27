/-
Both pin rates are compared with the same unpinned prefix. Thresholds are chosen before the field amplitude and desired inverse power.
-/
import FH.CY_PPower
import FH.Clip_NP_Cycle_Shell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

open FHG (wd Jd Pref TorOk)
open FHGR.U.W
open FH.RiskC
variable {d J : ℕ} {z : Fin 3 → ℝ}

def paidThr : Thr := ⟨16 * (fan:ℝ),fun _ _ _ _ => 0,1,one_pos⟩

omit [FHGR.U.Item3] in
theorem paidThr_pay (h : q.Ok F paidThr) : Pay q.ε₀ := by
  have t : 16 * (fan:ℝ) ≤ q.Df := h.Df.1
  have x := mul_le_mul_of_nonneg_left t h.e0.1.le
  exact ⟨h.e0.1,by linarith [h.e0.2.2]⟩

set_option maxHeartbeats 1600000 in
theorem profile (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h4 : SimplePath.Paired D₀ b cst rk t4)
    (hc : C10T rk (source b cst))
    (hF : Adm3 F) (hτ : F.X.P₀.τ = D₀.τ) (hCl : 0 < Cl) :
    ∃ T : Thr, ∀ Cy > (0:ℝ), ∀ p ≥ (0:ℝ), ∀ᶠ d : ℕ in atTop,
      F.Cp ≤ d ∧ ∀ q : Par, q.Ok F T → ∀ (μ m : ℝ) (J : ℕ) (z : Fin 3 → ℝ),
      TorOk F d J → InI (source b cst) F q d μ → FHG.Sub (source b cst) q.ε μ m →
      FHG.n3 z ≤ Cy*(d:ℝ)^(-F.γ) → ∀ g : ℝ, wd F d ≤ g → g ≤ 2*wd F d →
      (∀ i < Jd F q d, Assured rk (source b cst) F q Cl μ m g i ∧
        Assured rk (source b cst) F q Cl μ m 0 i) →
      Per d J q.ε₀ ((d:ℝ)^(-p))
        ((source b cst).pref F q μ (Jd F q d) (FHG.Fld.of z) g)
        (Pref (source b cst) F q μ d) := by
  obtain ⟨T,hT⟩ := Cycle.bridge hD h1 hLC h4 hCl hF hτ
  obtain ⟨Z,A,c0⟩ := c10z_of hc Cl hCl F hF hτ
  obtain ⟨Y,B,cy⟩ := c10y_of hc Cl hCl F hF hτ
  have shape := shapesY (b:=b) hD h1
  obtain ⟨C,m0⟩ := weak_y shape Z F hF hτ
  obtain ⟨D,my⟩ := weak_y shape Y F hF hτ
  refine ⟨(T.sup paidThr).sup ((A.sup B).sup (C.sup D)),fun a ha p hp => ?_⟩
  obtain ⟨k,cy⟩ := cy a ha
  obtain ⟨j,w⟩ := FHGR.big_ev hF.ok one_pos one_pos 0
  have td : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [td.eventually_ge_atTop F.Cp,td.eventually_ge_atTop (Real.exp 1),
    td.eventually (Cycle.rate_tilt b cst rk Cl hD hF a hp),td.eventually (tails Z hF hp),
    td.eventually (tails Y hF hp),eventually_ge_atTop j,eventually_ge_atTop k]
    with d dC de hg dz dy dj dk
  refine ⟨dC,?_⟩
  intro q hq μ m J z tor hi hs hz g hgw hgw' h
  have u := w d dj
  have d1 : 1 ≤ (d:ℝ) := by linarith [u.four]
  have d2 : 2 ≤ d := by exact_mod_cast (show 2 ≤ (d:ℝ) by linarith [u.four])
  have g0 : 0 ≤ g := (Real.exp_pos _).le.trans hgw
  have g1 : g ≤ 1 := by linarith [u.w2,u.g1]
  have gl : FHGR.G11 F d g := ⟨hgw,by linarith [u.w2]⟩
  have y : ∀ i < Jd F q d, FHGR.C17 (source b cst) F q Y μ i (FHG.Fld.of z) g := by
    intro i e
    exact cy q hq.right.left.right μ m d i _ _ dk hi hs gl e
      (by rw [FHGR.of_nm];exact hz) (fun l hl => (h l (hl.trans_lt e)).1)
  have z0 : ∀ i < Jd F q d, FHGR.C17 (source b cst) F q Z μ i FHG.Fld.zero 0 := fun i e =>
    c0 q hq.right.left.left μ m d i 0 d1 hi hs le_rfl zero_le_one
      (fun l hl => (h l (hl.trans_lt e)).2)
  refine ⟨d2,(show 0 < d by omega).trans_le tor.2.2.1,paidThr_pay hq.left.right,
    my q hq.right.right.right μ m d _ g d1 hi hs g0 g1 _ y,
    m0 q hq.right.right.left μ m d _ 0 d1 hi hs le_rfl zero_le_one _ z0,?_⟩
  have hr := R0_pos hq
  have l : 1 ≤ Real.log (2+(d:ℝ)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have e := stop_le hF hr (Nat.cast_nonneg (α:=ℝ) d) l le_rfl
  have lft := dy q _ μ _ _ _ hr e (fun i h _ => y i h)
  have rgt := dz q _ μ _ _ _ hr e (fun i h _ => z0 i h)
  have mid := hg q (hT _ hq.left.left) μ m d _ z d1 hi hs hz g0 hgw'
    (fun i a => h i (a.trans_le e))
  exact ((lft.trans mid).trans rgt.symm).mono (by linarith)

#print axioms profile
end FH.RiskH.NP.Cycle
