/-
Identify the stages common to the reference and positive-rate prefixes. The common window ends at log(2+u) raised to M₀.
-/
import FH.C13_Series
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

def stop (F : Fix3) (q : Par) (u : ℝ) : ℕ := sInf {i | Real.log (2+u)^F.M₀ < Rj F q i}

theorem stop_small (hi : i < stop F q u) : Rj F q i ≤ Real.log (2+u)^F.M₀ := by
  by_contra h
  exact (not_le.mpr hi) (Nat.sInf_le (show i ∈ {i | Real.log (2+u)^F.M₀ < Rj F q i} from not_le.mp h))

theorem stop_large (hF : F.Ok) (hr : 0 < q.R₀) (u : ℝ) :
    Real.log (2+u)^F.M₀ < Rj F q (stop F q u) := by
  refine Nat.sInf_mem (s := {i | Real.log (2+u)^F.M₀ < Rj F q i}) ?_
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (Real.log (2+u)^F.M₀/q.R₀) hF.s.2.1
  exact ⟨i,(show Real.log (2+u)^F.M₀ < q.R₀*F.rh^i from by
    rw [mul_comm];exact (div_lt_iff₀ hr).mp hi)⟩

theorem stop_iff (hF : F.Ok) (hr : 0 < q.R₀) :
    stop F q u ≤ i ↔ Real.log (2+u)^F.M₀ < Rj F q i := by
  constructor
  · intro h
    exact (stop_large hF hr u).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hF.s.2.1.le h) hr.le)
  intro h
  exact Nat.sInf_le h

theorem stop_le [FHGR.U.Item3] (hF : Adm3 F) (hr : 0 < q.R₀)
    (h0 : 0 ≤ u) (hu : 1 ≤ Real.log (2+u)) (hD : u ≤ D) : stop F q u ≤ Jd F q D := by
  have m0 : 0 ≤ F.M₀ := by
    by_contra! h; nlinarith [hF.s.1,hF.s.2.2.2.2.1]
  have u0 : 0 < 2 + u := by linarith
  refine (stop_iff hF.ok hr).mpr (lt_of_le_of_lt ?_ (Rj_mem hF.ok hr D))
  exact (Real.rpow_le_rpow (by linarith) (Real.log_le_log u0 (by linarith)) m0).trans
    (Real.rpow_le_rpow_of_exponent_le (hu.trans (Real.log_le_log u0 (by linarith))) hF.s.2.2.2.2.2)

theorem stop_early (hF : F.Ok) (hr : 0 < q.R₀)
    (hu : 0 < u) (h : 2*Real.log (2+u)^F.M₀ ≤ u/2)
    (hj : u ≤ 2*Rj F q j) : stop F q u ≤ j :=
  (stop_iff hF hr).mpr (by linarith)

#print axioms stop_iff
end FH.C13
