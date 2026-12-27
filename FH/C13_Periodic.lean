/-
G.16. Every non-common term is now controlled, including the unequal reference and torus sides.
-/
import FH.C13_Zper
import FH.C13_Tilt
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

theorem tor_fee (hF : Adm3 F) (h : 1 ≤ D) :
    Real.exp (-(2*D^F.κs)) * Real.exp 1 ≤ wd F D := by
  have e := Real.one_le_rpow h (FHGR.exps9 hF.ok).1.le
  rw [←Real.exp_add,wd,Real.exp_le_exp]
  linarith

theorem rate16 (co : CommonTilt rk M)
    (c : C10zS rk M) (v : C10yS rk M) (l : RefInclusive rk M)
    (g8 : G_8S rk M) (sh : ShapesY M) : FH.RS16.Rate16 rk M := by
  intro F hF hτ s₀ CK hCK
  obtain ⟨t1,a,h1⟩ := tor_reference c l hF hτ s₀ hCK
  obtain ⟨t2,h2⟩ := tor_actual v g8 sh co hF hτ s₀ hCK
  refine ⟨(t1.sup t2).sup ⟨2,fun _ _ _ _ => 0,1,one_pos⟩,fun Cy cy => ?_⟩
  obtain ⟨b,h2⟩ := h2 Cy cy
  refine ⟨240001,by norm_num,2 * max 2 (max a b),fun q hq μ m D z d hD dd ds hz h9 p _ => ?_⟩
  have e : max 2 (max a b) ≤ (d:ℝ) := by linarith
  simp only [max_le_iff] at e
  have a1 : 1 ≤ (d:ℝ) := by linarith [e.1]
  have d0 : (0:ℝ) < d := by linarith
  have d2 : 2 ≤ d := by exact_mod_cast e.1
  have hε : q.ε₀ ≤ 1/2 := by
    have df : 2 ≤ q.Df := hq.right.Df.1
    nlinarith [hq.e0.1,hq.e0.2.2]
  have hn : FHG.n3 z ≤ Cy*(d:ℝ)^(-F.γ) := by
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ cy.le)
    rw [Real.rpow_neg (d0.le.trans ds),Real.rpow_neg d0.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow d0.le ds hF.gpos.le)
  have hr := h1 q hq.left.left μ m d D e.2.1 ds (by linarith) h9
  obtain ⟨hw,hl⟩ := h2 q hq.left.right μ m d z e.2.2 hn h9
  have hδ := (hr.trans hl.symm).mono (b:=(d:ℝ)⁻¹) (by rw [Real.rpow_neg_one];linarith)
  refine (tor_z _ _ (Real.exp_pos _).le (tor_fee hF a1) hδ (weak p) hw hε d2).trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (zero_le _)
  gcongr

#print axioms rate16
end FH.C13
