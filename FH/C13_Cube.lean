/-
G.7 at zero field. The remaining model-specific C.13 estimate occurs only in Common.
-/
import FH.C13_Left
import FH.C13_Right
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

theorem rate7 (com : Common rk M) (c : C10zS rk M) (l : LC0S rk M) (sh : Shapes M) :
    FH.RS16.Rate7 rk M := by
  refine ⟨240012,by norm_num,fun F hF hτ s₀ C17c Clow CK hCK => ?_⟩
  obtain ⟨t1,a,h1⟩ := left com hF hτ Clow C17c
  obtain ⟨t2,b,h2⟩ := right c l hF hτ s₀
  obtain ⟨t3,h3⟩ := actual c sh hF hτ Clow C17c
  refine ⟨(t1.sup t2).sup (t3.sup ⟨max 128 (max a b),fun _ _ _ _ => 0,1,one_pos⟩),
    fun Cy _ => ⟨0,fun q hq μ m d g y j u _ h uDf hu loc Q lam ext cq qs adm ex mk pres n ts ev hm ht fresh he run => ?_⟩⟩
  have df := hq.right.right.Df.1
  simp only [max_le_iff] at df
  have u128 : 128 ≤ u := by linarith [df.1]
  have u0 : 0 ≤ u := by linarith
  have ua : a ≤ u := by linarith [df.1,df.2.1]
  have ub : b ≤ u := by linarith [df.1,df.2.2]
  have d1 : 1 ≤ (d:ℝ) := by linarith [h.h_d]
  have du : u ≤ (d:ℝ) := by linarith [h.h_d]
  have g0 : 0 < g := (Real.exp_pos _).trans_le h.h_g11.1
  have g1 := (rate_bound g0 u0 hu).2
  have hc : ∀ i < j, Real.log (2+u)^F.M₀ < Rj F q i → FHGR.C17 M F q C17c μ i FHG.Fld.zero g :=
    fun i hi hc => (h.h_c17 i hi hc).2
  have inp := h.h_inp
  rw [min_eq_left (inp_range hF u0 hu hCK)] at inp
  obtain ⟨sj,hl⟩ := h1 q hq.left.left μ m d u g j d1 h.h_i h.h_sub ua du h.h_uj g0 hu h.h_lc hc
  have hr := h2 q hq.left.right μ m d u d1 h.h_i h.h_sub ub du inp
  have hw := h3 q hq.right.left μ m d u g j d1 h.h_i h.h_sub g0.le g1
    (fun i hi => (h.h_lc i (hi.trans_le sj) (stop_small hi)).1) hc
  have hε : q.ε₀ ≤ 1/2 := by nlinarith [df.1,hq.e0.1,hq.e0.2.2]
  have src : Sources Q pres mk := by
    rcases hm with ⟨rfl,rfl⟩|⟨G,ok,rfl,rfl⟩
    · exact Sources.wall adm
    exact Sources.graph adm ok
  have hδ : Delta Q.s⁻¹ (M.pref F q μ j FHG.Fld.zero g) (Pref M F q μ u) := by
    refine (hl.trans hr.symm).mono ?_
    rw [qs,Real.rpow_neg_one];linarith
  have e := comparison_box src ht fresh he ex run cq (qs.symm ▸ u128)
    hε hw (weak loc.c11) hδ
  rw [qs] at e
  exact e

#print axioms rate7
end FH.C13
