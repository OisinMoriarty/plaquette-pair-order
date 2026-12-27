/-
Tail estimates for the zero-rate prefix from the rate-zero LC induction.
-/
import FH.C13_Inputs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

open FH.RiskC
variable [FHGR.U.Item3]

theorem right (c : C10zS rk M) (l : LC0S rk M)
    (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) :
    ∃ t : Thr, ∃ u₀ : ℝ, ∀ q : Par, q.Ok F t → ∀ μ m D u,
      1 ≤ D → InI M F q D μ → FHG.Sub M q.ε μ m → u₀ ≤ u → u ≤ D →
      FHGR.U.Inp rk M F q s₀ μ m u →
      Delta (u^(-(1:ℝ))/3) (Pref M F q μ u) (M.pref F q μ (stop F q u) FHG.Fld.zero 0) := by
  obtain ⟨Cl,cl,l⟩ := l
  obtain ⟨t1,l⟩ := l F hF hτ s₀
  obtain ⟨C,t2,c⟩ := c Cl cl F hF hτ
  obtain ⟨b,hb⟩ := eventually_atTop.1 (tails C hF zero_le_one)
  obtain ⟨a,ha⟩ := FHGR.log_small F.M
  refine ⟨t1.sup t2,max (max a b) (Real.exp 1),fun q hq μ m D u hD hμ hs hu d inp => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hu
  obtain ⟨a1,b1⟩ := max_le_iff.mp h1
  have hr := R0_pos hq
  have u0 := (Real.exp_pos 1).le.trans h2
  have u1 : 1 ≤ Real.log (2+u) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have jj := Jd_mono hF.ok hr u0 d
  refine hb u b1 q M μ 0 FHG.Fld.zero _ hr (stop_le hF hr u0 u1 le_rfl) ?_
  intro i hi _
  refine c q hq.right μ m D i 0 hD hμ hs le_rfl zero_le_one ?_
  intro k hk
  have hj := hk.trans_lt hi
  refine l q hq.left μ m D k hD hμ hs (hj.trans_le jj) ⟨fun x hx hxu => inp.1 x hx ?_,inp.2⟩
  linarith [FHGR.Rj_lt hj,ha u a1]

#print axioms right
end FH.C13
