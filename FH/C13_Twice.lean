/-
Doubling the side adds at most one reference stage, and all the required LC windows still fit.
-/
import FH.C13_Inputs
import FH.C13_Ref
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

omit [Item3] in
theorem doubling (hF : F.Ok) :
    ∃ u₀ : ℝ, ∀ u D : ℝ, u₀ ≤ u → u ≤ D → D ≤ 2*u →
      Real.log (2+D)^F.M ≤ Real.log (2+u)^F.M * F.rh := by
  have m : 0 < F.M := by nlinarith [hF.s.1,hF.s.2.2.2.1]
  have hr := hF.s.2.1
  have rh : 0 < F.rh := by linarith
  set c := F.rh ^ (1/F.M) with hc
  have c1 : 1 < c := Real.one_lt_rpow hr (by positivity)
  refine ⟨Real.exp (Real.log 2 / (c-1)),fun u D u0 uD hd => ?_⟩
  have up := (Real.exp_pos _).trans_le u0
  have u1 : 0 < 2+u := by linarith
  have s : Real.log 2 ≤ Real.log (2+u) * (c-1) :=
    (div_le_iff₀ (by linarith : 0 < c-1)).mp ((Real.le_log_iff_exp_le u1).mpr (by linarith))
  have h2 : Real.log (2+D) ≤ Real.log (2+u) * c := by
    have t := Real.log_le_log (by linarith : 0 < 2+D) (by linarith : 2+D ≤ 2*(2+u))
    rw [Real.log_mul two_ne_zero u1.ne'] at t
    linarith
  have t := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h2 m.le
  rwa [Real.mul_rpow (Real.log_nonneg (by linarith)) (by linarith),hc,←Real.rpow_mul rh.le,
    one_div,inv_mul_cancel₀ m.ne',Real.rpow_one] at t

theorem last_ref (hF : Adm3 F) (hCK : 0 < CK) :
    ∃ u₀ : ℝ, ∀ (d : ℕ) (D : ℝ) (q : Par),
      u₀ ≤ d → (d:ℝ) ≤ D → D ≤ 2*d → 0 < q.R₀ →
      ∀ i < Jd F q D, i ≤ Jd F q d ∧ 2*Rj F q i ≤ CK*(d:ℝ)^(F.κs/F.ξ) := by
  have rr : 0 < F.rh := lt_trans one_pos hF.s.2.1
  obtain ⟨u₀,a⟩ := doubling hF.ok
  obtain ⟨n,b⟩ := FHGR.big_ev hF.ok (div_pos hCK rr) one_pos 0
  refine ⟨max u₀ n,fun d D q t hd dz hr i hi => ?_⟩
  obtain ⟨h0,h1⟩ := max_le_iff.mp t
  have e := (FHGR.Rj_lt hi).trans (a d D h0 hd dz)
  constructor
  · by_contra! h
    have r : Rj F q (Jd F q d) * F.rh ≤ Rj F q i := by
      rw [Rj,Rj,mul_assoc,←pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF.s.2.1.le h) hr.le
    exact not_lt_of_ge (r.trans e) (mul_lt_mul_of_pos_right (Rj_mem hF.ok hr d) rr)
  have j := (b d (by exact_mod_cast h1)).lg
  rw [div_mul_eq_mul_div,le_div_iff₀ rr] at j
  linarith

#print axioms last_ref
end FH.C13
