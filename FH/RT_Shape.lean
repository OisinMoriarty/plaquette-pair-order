/-
Positive-rate shape and single-stage bounds including nonzero fields.
-/
import FH.RCB_All
import FH.HX_WR
import FH.X_G7
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskT
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu FH.RiskC
open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W FHGR.U.X
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par} {P : Params}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j d : ℕ} {t : Thr} {Q : Box} {lam : Record}
variable {y : Fld} {ext : ExtM} {Φ : MPot}

section
open FHGR.U.W FHGR.U FHG
open FH.HI FH.PA FH.P FH.R6
variable [FHGR.U.Item3]
def RealShapes (M : FHG.Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ →
  ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m D g : ℝ, 1 ≤ D →
  InI M F q D μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
  ∀ y : FHG.Fld, (∀ X h mk,M.pref F q μ 0 y g X h mk = 0) ∧
  ∀ J, FH.RiskC.Shape (M.pref F q μ J y g)

theorem real_shapes {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} 
    {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : RealShapes (modelP D (prefB D b cst)) := by
  obtain ⟨t, hm⟩ := FH.SY.prefB_meas hD (b := b) h1
  obtain ⟨t', hc⟩ := FH.SY.supp_range h1 b
  intro F hF hτ
  refine ⟨(t F).sup (t' F),fun q hq μ m S g hS hi hs g0 g1 y => ?_⟩
  have hsm : FHG.Sub (modelP0 D) q.ε μ (mP D q.ε μ) := by
    have i : m = mP D q.ε μ := hs.2
    rw [← i]; exact hs
  refine ⟨fun X h mk => prefB_zero _ _ X h mk,fun J => ?_⟩
  exact ⟨prefB_reads _ _ _,
    hm F hF hτ q hq.left μ _ S g hS hi hsm g0 g1 J _,
    fun h mk => (hc F hF hτ q hq.right μ _ J _ g mk).1 h,
    fun X hX w mk => (hc F hF hτ q hq.right μ _ J _ g mk).2 X hX w⟩
end
#print axioms real_shapes

theorem smaller {k i : ℕ} (h : F.Ok) (r : 0 < q.R₀) (hk : k ≤ i) :
    Rj F q k ≤ Rj F q i := mul_le_mul_of_nonneg_left
  (pow_le_pow_right₀ h.s.2.1.le hk) r.le

variable {r : FHG.RankRule}
theorem collect [FHGR.U.Item3] (h : C10yS r M) (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ)
    (Clow C17c : ℝ) :
    ∃ C : ℝ, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
    ∀ s₀ CK μ m d g y j u, d0 ≤ d → Dat7 r M F q s₀ C17c CK Clow Cy μ m d g y j u →
    ∀ i < j, FHGR.C17 M F q C μ i y g := by
  obtain ⟨C,t,H⟩ := h (max 1 Clow) (lt_max_of_lt_left one_pos) F hF hτ
  refine ⟨max C C17c,t,fun Cy hc => ?_⟩
  obtain ⟨d0,p⟩ := H Cy hc
  refine ⟨d0,fun q hq s₀ CK μ m d g y j u hd a i hi => ?_⟩
  have x : ∃ B, B ≤ max C C17c ∧ FHGR.C17 M F q B μ i y g := by
    rcases le_or_gt (Rj F q i) (Real.log (2 + u)^F.M₀) with z|z
    · refine ⟨C,le_max_left ..,p q hq μ m d i g y hd a.h_i a.h_sub a.h_g11
        (hi.trans_le a.h_j) a.h_y (fun k hk => ?_)⟩
      have k0 := Rj_pos hF.ok (R0_pos hq) k
      exact FHGR.U.LC.mono k0.le (a.h_lc k (hk.trans_lt hi)
        ((smaller hF.ok (R0_pos hq) hk).trans z)).1 (le_max_right ..)
    exact ⟨C17c,le_max_right ..,(a.h_c17 i hi z).1⟩
  obtain ⟨_,hx,β,v,βz⟩ := x
  refine ⟨β,v,fun z S hS => (βz z S hS).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (Rj_pos hF.ok (R0_pos hq) i).le _))
    (Real.exp_pos _).le

#print axioms collect
end FH.RiskT
