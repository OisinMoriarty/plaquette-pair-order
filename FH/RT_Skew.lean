/-
Uniform control of every skew factor. The field convention includes horizontal and temporal currents.
-/
import FH.RT_Field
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

variable {n : ℕ}

theorem per_skew (h : y.nm ≤ 1/16) (e : FreeEvent) :
    Real.exp (-(8*y.nm)) ≤ 1+y.s*FHG.skw y.hor e := by
  have a := (abs_le.1 (skew_err y e)).1
  have p := field_nn y
  have t : 1 ≤ (1 - y.nm*4) * Real.exp (8*y.nm) := by
    have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8*y.nm))
      (show 0 ≤ 1-y.nm*4 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h p]
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem skew_lower (h : y.nm ≤ 1/16) (fl : FreeList) :
    expE (-(8*y.nm*(fl.1:ℝ))) ≤ FHG.skewF y fl := by
  have z : -(8*y.nm*(fl.1:ℝ)) = ∑ _ : Fin fl.1, -(8*y.nm) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [z,expE,Real.exp_sum,er,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_le_prod' (fun i _ => ENNReal.ofReal_le_ofReal (per_skew h (fl.2.2 i)))

theorem skew_upper (y : Fld) (fl : FreeList) :
    FHG.skewF y fl ≤ expE (4*y.nm*(fl.1:ℝ)) := by
  have z : 4*y.nm*(fl.1:ℝ) = ∑ _ : Fin fl.1, 4*y.nm := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [z,expE,Real.exp_sum,er,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine Finset.prod_le_prod' (fun i _ => ENNReal.ofReal_le_ofReal ?_)
  linarith [(abs_le.mp (skew_err y (fl.2.2 i))).2,Real.add_one_le_exp (4*y.nm)]

theorem weight_fact (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ)
    (Q : Box) (w w' : Word) (L : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w w' L ts ev =
      weight P g 0 0 Q w w' L ts ev * expE ((∑ i,b i * current P Q ev
        (occupation Q w (allActs L ts ev)) i) + Ψ ⟨w,allActs L ts ev⟩) := by
  simp only [weight,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  split
  · rw [expE,er,← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc _ (Real.exp _) _,← Real.exp_add,
      ← add_assoc]
  rw [zero_mul]
#print axioms skew_lower
#print axioms skew_upper
#print axioms weight_fact
end FH.RiskT
