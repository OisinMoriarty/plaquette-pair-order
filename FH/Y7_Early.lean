/-
FH.Y7_Early. Sum first differences in the part of the prefix with local comparison available.
-/
import FH.Y7_Box
import FH.E8_Vol
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.C FH.R6 Classical
local notation "er" => ENNReal.ofReal
open FH FH.HX.Cu FH.BR FH.C13 FHG FHGR.U FHGR.U.W FHGR.U.X
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {D C μ m g s₀ C₁₇ CK Cl Cy u a b ε : ℝ} {j J i d : ℕ} {y : FHG.Fld}
    {Φ Ψ Υ : FHG.MPot} {Q : Box}

theorem early [Item3] (f : Increment rk M) (hF : Adm3 F) (ht : F.X.P₀.τ = M.τ) (Cl : ℝ) :
    ∃ t : Thr, ∀ Cy > 0, ∃ d₀ : ℕ, ∀ q : FHG.Par, q.Ok F t →
    ∀ s₀ C₁₇ CK μ m d g y j u, d₀ ≤ d →
    FHGR.U.X.Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g y j u → g ≤ 1 →
    (∀ Y X x mk, M.pref F q μ 0 Y g X x mk = 0) →
    let j' := min j (stop F q u)
    FDiff y.nm (M.pref F q μ j' y g) (M.pref F q μ j' (align y) g) := by
  obtain ⟨t,a⟩ := f 1 (max Cl 1) one_pos (lt_max_of_lt_right one_pos) F hF ht
  refine ⟨t,?_⟩
  intro Cy hCy
  obtain ⟨d₀,r⟩ := log_pow_small hF.ok.gpos (11*F.M) hCy
  refine ⟨max d₀ 1,?_⟩
  intro q hq s₀ C₁₇ CK μ m d g y j u hd v g1 z0
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (max_le_iff.mp hd).2
  have g0 : 0 < g := (Real.exp_pos _).trans_le v.h_g11.1
  have hr : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have hy : y.nm ≤ Real.log (2+d)^(-11*F.M) := by
    have l : 0 < Real.log (2+(d:ℝ)) := Real.log_pos (by linarith)
    refine v.h_y.trans ?_
    rw [show -11 * F.M = -(11*F.M) by ring,Real.rpow_neg l.le,← one_div,le_div_iff₀ (by positivity)]
    exact r d (max_le_iff.mp hd).1
  let N := min j (stop F q u)
  intro _ ω mk z T hT
  let p := fun i X => changeY (fun Y => M.pref F q μ i Y g) y X ω mk
  have f0 : ∀ X, p 0 X = 0 := fun X => by simp [p,changeY,z0]
  have step : ∀ i < N, ∑ X ∈ T, |p (i+1) X - p i X| ≤
      1 / 2 * (1/2)^i * (Real.sqrt y.nm)^2 := by
    intro i hi
    obtain ⟨l,b⟩ := lt_min_iff.mp hi
    rw [Real.sq_sqrt (show 0 ≤ y.nm from Real.sqrt_nonneg _)]
    refine a q hq μ m d i g y h1 v.h_i v.h_sub g0.le g1 (l.trans_le v.h_j) hy ?_ ω mk z T hT
    intro k hk
    have c := (v.h_lc k (hk.trans_lt l) (stop_small (hk.trans_lt b))).1
    exact c.mono (Rj_pos hF.ok hr k).le (le_max_left _ _)
  have goal := E8.accum one_pos p T f0 step
  rw [Real.sq_sqrt (show 0 ≤ y.nm from Real.sqrt_nonneg _),one_mul] at goal
  exact goal

#print axioms early
end FH.Y7
