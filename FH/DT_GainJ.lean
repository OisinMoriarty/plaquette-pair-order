/-
At the selected scale the change of variables pays the full retiming cost and a power of the ratio of widths.
-/
import FH.DT_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
open Classical
variable {n H l p : ℕ} {a s r R d C : ℝ} {rev : Bool} {ts : Fin n → ℝ}

def tag (t r v : ℝ) := if t ∈ Set.Ico 0 r then v else 1

theorem tag_nn {v : ℝ} (hv : 0 ≤ v) (t r : ℝ) : 0 ≤ tag t r v := by
  unfold tag; split <;> positivity

theorem tag_prod (rev : Bool) (a r v : ℝ) (ts : Fin n → ℝ) :
    ∏ i, tag (coord rev a (ts i)) r v = v^(box rev a r ts).card := by
  rw [box,← Finset.prod_const,Finset.prod_filter]
  rfl

theorem slope_one (ha : Amp C H) (e : R = 2^H*r) (sd : 0 < d) (ds : d ≤ r) (w : Width s r R)
    (t : ℝ) :
    tag t s (d/s) * tag t r ((2*Real.exp C)^2) * tag t R (1/2) ≤ slope s r R t := by
  obtain ⟨s0,sr,rR,_⟩ := w
  have r0 := s0.trans sr
  have e1 : 4 * (2*Real.exp C)^2 * d ≤ R := by rw [e]; exact mul_le_mul ha ds sd.le (by positivity)
  have e2 : 4 * (2*Real.exp C)^2 * r ≤ R := by rw [e]; exact mul_le_mul_of_nonneg_right ha r0.le
  by_cases tn : t < 0
  · simp [tag,slope,join,tn,tn.not_ge]
  have tp := not_lt.1 tn
  by_cases h1 : t < s
  · simp only [tag,Set.mem_Ico,tp,h1,h1.trans sr,h1.trans (sr.trans rR),and_self,if_true,
      slope,join,if_neg tn]
    field_simp
    nlinarith [Real.exp_pos C]
  by_cases h2 : t < r
  · simp only [tag,Set.mem_Ico,tp,h1,h2,h2.trans rR,true_and,if_false,if_true,
      slope,join,if_neg tn,one_mul]
    field_simp
    nlinarith [Real.exp_pos C]
  by_cases h3 : t < R <;> simp [tag,slope,join,tp,tn,h1,h2,h3]

theorem pow_absorb (hC : 0 ≤ C) {k u : ℕ} (hu : u ≤ 2*k) :
    Real.exp (C*u) ≤ ((2*Real.exp C)^2)^k * (1/2)^u := by
  rw [← pow_mul,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_comm C,Real.exp_nat_mul,← mul_pow,mul_comm (Real.exp C)]
  exact pow_le_pow_right₀ (by linarith [Real.one_le_exp hC]) hu

theorem gain (ha : Amp C H) (hC : 0 ≤ C) (e : R = 2^H*r) (sd : 0 < d) (ds : d ≤ r)
    (ss : s ≤ d) (w : Width s r R) (h : p ≤ (box rev a s ts).card)
    (k : (box rev a R ts).card ≤ 2 * (box rev a r ts).card) :
    (d/s)^p * Real.exp (C*(box rev a R ts).card) ≤ ∏ i, jac rev a s r R (ts i) := by
  have s0 := w.pos
  refine le_trans (b := ∏ i, tag (coord rev a (ts i)) s (d/s) *
      tag (coord rev a (ts i)) r ((2*Real.exp C)^2) * tag (coord rev a (ts i)) R (1/2)) ?_
      (Finset.prod_le_prod (fun i _ => mul_nonneg
        (mul_nonneg (tag_nn (by positivity) _ _) (tag_nn (by positivity) _ _)) (tag_nn (by norm_num) _ _))
        (fun i _ => slope_one ha e sd ds w _))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,tag_prod,tag_prod,tag_prod,mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ ((one_le_div s0).2 ss) h) (pow_absorb hC k)
    (Real.exp_pos _).le (by positivity)

end Alter
end FH.DT
#print axioms FH.DT.Alter.gain
