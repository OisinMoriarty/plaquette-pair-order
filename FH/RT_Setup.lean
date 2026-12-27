/-
A common real-stage estimate for the actual kernels of G.7.
-/
import FH.RT_Inc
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

structure Ready (P : Params) (g : ℝ) (y : Fld) (Φ : MPot) : Prop where
  μ : |P.μ| ≤ 2 * P.ε₀
  ν : |P.ν| ≤ 6
  ε : 0 ≤ P.ε₀
  pin : 0 < g
  pin' : g < 1
  small : y.nm ≤ 1/16
  weak : Weak P.ε₀ Φ

theorem Ready.test (r : Ready P g y Φ) : FHGR.Hof g ≠ 0 := by
  rw [FHGR.Hof,if_neg r.pin.ne',FHG.er]
  exact (ENNReal.ofReal_pos.mpr (Real.log_pos
    ((lt_div_iff₀ r.pin).mpr (by simpa using r.pin')))).ne'

open FH.HI FH.PA FH.R6 FH.P

theorem actual [FHGR.U.Item3] {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} 
    {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1)
    {r : FHG.RankRule} (h : C10yS r (modelP D (prefB D b cst)))
    (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = D.τ) (Clow C17c : ℝ) :
    ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
    ∀ s₀ CK μ m d g y j u, d0 ≤ d →
    Dat7 r (modelP D (prefB D b cst)) F q s₀ C17c CK Clow Cy μ m d g y j u →
    Ready (prm (modelP D (prefB D b cst)) F q μ m) g y
      ((modelP D (prefB D b cst)).pref F q μ j y g) := by
  obtain ⟨C,t₁,h₁⟩ := collect h hF hτ Clow C17c
  obtain ⟨t₂,h₂⟩ := real_shapes (b:=b) hD h1 F hF hτ
  obtain ⟨t₃,h₃⟩ := sum_stages hF C
  obtain ⟨t₄,h₄⟩ := FH.HX.Ex.prm_bd hD (prefB D b cst)
  refine ⟨(t₁.sup t₂).sup (t₃.sup t₄),fun Cy hc => ?_⟩
  obtain ⟨d1,p⟩ := h₁ Cy hc
  obtain ⟨d2,v⟩ := log_pow_small hF.ok.gpos 0 (show 0 < 4 by norm_num)
  obtain ⟨d3,w⟩ := log_pow_small hF.ok.gpos 0 (show 0 < 16*Cy by positivity)
  refine ⟨max (max d1 d2) (max d3 1),fun q hq s₀ CK μ m d g y j u hd a => ?_⟩
  simp only [max_le_iff] at hd
  have vp := v d hd.1.2
  have wp := w d hd.2.1
  rw [Real.rpow_zero,mul_one] at vp wp
  have d₀ : (1:ℝ) ≤ d := by exact_mod_cast hd.2.2
  have g₀ : 0 < g := (Real.exp_pos _).trans_le a.h_g11.1
  have g₁ : g < 1 := by linarith [a.h_g11.2]
  obtain ⟨ε₀,_,hμ,hν⟩ := h₄ F hF q hq.right.right _ μ m d₀ a.h_i a.h_sub
  obtain ⟨z,u'⟩ := h₂ q hq.left.right μ m _ g d₀ a.h_i a.h_sub g₀.le g₁.le y
  exact ⟨hμ,hν,ε₀,g₀,g₁,by linarith [a.h_y],h₃ q hq.right.left _ _ _ _ j z (u' j)
    (p q hq.left.left s₀ CK μ m d g y j u hd.1.1 a)⟩

#print axioms Ready.test
#print axioms actual
end FH.RiskT
