/-
Positive-rate incidence from the early LC hypothesis and the late C.17 estimates.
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

theorem actual (c : C10zS rk M) (sh : Shapes M)
    (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (Clow C17c : ℝ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m D u g j,
      1 ≤ D → InI M F q D μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
      (∀ i < stop F q u, FHGR.U.LC rk M F q μ m i g (q.Λ + 1) 1 Clow) →
      (∀ i < j, Real.log (2+u)^F.M₀ < Rj F q i → FHGR.C17 M F q C17c μ i FHG.Fld.zero g) →
      Weak q.ε₀ (M.pref F q μ j FHG.Fld.zero g) := by
  obtain ⟨C,t1,c⟩ := c (max Clow 1) (lt_max_of_lt_right one_pos) F hF hτ
  obtain ⟨t2,sh⟩ := weak_c17 sh (max C C17c) F hF hτ
  refine ⟨t1.sup t2,fun q hq μ m D u g j hD hμ hs g0 g1 l h => ?_⟩
  have hr := R0_pos hq
  refine sh q hq.right μ m D j g hD hμ hs g0 g1 ?_
  intro i hi
  rcases lt_or_ge i (stop F q u) with early|late
  · refine enlarge hF.ok hr (c q hq.left μ m D i g hD hμ hs g0 g1 ?_) (le_max_left _ _)
    intro k hk
    exact (l k (hk.trans_lt early)).mono (Rj_pos hF.ok hr k).le (le_max_left _ _)
  · exact enlarge hF.ok hr (h i hi ((stop_iff hF.ok hr).mp late)) (le_max_right _ _)

theorem left (com : Common rk M)
    (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (Clow C17c : ℝ) :
    ∃ t : Thr, ∃ u₀ : ℝ, ∀ q : Par, q.Ok F t → ∀ μ m D u g j,
      1 ≤ D → InI M F q D μ → FHG.Sub M q.ε μ m → u₀ ≤ u → u ≤ D →
      (u ≤ 2*Rj F q j ∨ j = Jd F q D) → 0 < g →
      FHG.cstar F.X.P₀ * u^F.ξ ≤ Real.log (1/g) →
      (∀ i < j, Rj F q i ≤ Real.log (2+u)^F.M₀ →
        FHGR.U.LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ FHGR.U.LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) →
      (∀ i < j, Real.log (2+u)^F.M₀ < Rj F q i → FHGR.C17 M F q C17c μ i FHG.Fld.zero g) →
      stop F q u ≤ j ∧ Delta (u^(-(1:ℝ))/3+u^(-(1:ℝ))/3) (M.pref F q μ j FHG.Fld.zero g)
        (M.pref F q μ (stop F q u) FHG.Fld.zero 0) := by
  obtain ⟨t,b,h⟩ := com (max Clow 1) (lt_max_of_lt_right one_pos)
    F hF hτ F.ξ (xi_pos hF) _ (cs_pos F) 1 zero_le_one
  obtain ⟨p,hp⟩ := eventually_atTop.1 (tails C17c hF zero_le_one)
  obtain ⟨a,ha⟩ := FHGR.log_small F.M₀
  refine ⟨t,max (max a b) (max p (Real.exp 1)),fun q hq μ m D u g j hD hμ hs hu d oj g0 hg l c => ?_⟩
  simp only [max_le_iff] at hu
  have hr := R0_pos hq
  have u0 := (Real.exp_pos 1).trans_le hu.2.2
  have u1 : 1 ≤ Real.log (2+u) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [hu.2.2])
  have sj : stop F q u ≤ j := by
    rcases oj with h|rfl
    · exact stop_early hF.ok hr u0 (ha u hu.1.1) h
    exact stop_le hF hr u0.le u1 d
  refine ⟨sj,(hp u hu.2.1 q M μ g FHG.Fld.zero j hr sj c).trans ?_⟩
  refine h q hq μ m D u g hD hμ hs hu.1.2 g0.le (rate_bound g0 u0.le hg).1 ?_
  intro i hi
  obtain ⟨l1,l2⟩ := l i (hi.trans_le sj) (stop_small hi)
  exact ⟨l1.mono (Rj_pos hF.ok hr i).le (le_max_left _ _),l2.mono (Rj_pos hF.ok hr i).le (le_max_left _ _)⟩

#print axioms actual
#print axioms left
end FH.C13
