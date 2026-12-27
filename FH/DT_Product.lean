/-
Passage from the one-dimensional change-of-variables inequality to a finite product.
-/
import FH.DT_Jac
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
variable {n : ℕ} {f j : ℝ → ℝ}
def cons (z : ℝ × (Fin n → ℝ)) : Fin (n+1) → ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm z

theorem cons_ms : Measurable (cons (n := n)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurable

theorem cons_zero (r : ℝ) (t : Fin n → ℝ) : cons (r,t) 0 = r := by
  simp [cons]

theorem cons_succ (r : ℝ) (t : Fin n → ℝ) (i : Fin n) : cons (r,t) i.succ = t i := by
  simp [cons]

theorem cons_comp (f : ℝ → ℝ) (r : ℝ) (t : Fin n → ℝ) :
    f ∘ cons (r,t) = cons (f r,f ∘ t) := by
  funext i; cases i using Fin.cases <;> simp only [Function.comp_apply,cons_zero,cons_succ]

theorem lint_cons {g : (Fin (n+1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x) = ∫⁻ r, ∫⁻ t, g (cons (r,t)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  rw [← h.lintegral_comp hg,Measure.volume_eq_prod]
  exact lintegral_prod _ (hg.comp cons_ms).aemeasurable

theorem OK.ms (h : OK f j) {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x : Fin n → ℝ => (∏ i, er (j (x i))) * g (f ∘ x) := by
  refine (Finset.measurable_prod _ fun i _ => (h.meas.comp (measurable_pi_apply i)).ennreal_ofReal).mul ?_
  exact hg.comp (measurable_pi_lambda _ fun i => h.mono.monotone.measurable.comp (measurable_pi_apply i))

theorem OK.pi (h : OK f j) {n : ℕ} {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Fin n → ℝ, (∏ i, er (j (x i))) * g (f ∘ x)) ≤ ∫⁻ x, g x := by
  induction n with
  | zero =>
    refine lintegral_mono fun x => ?_
    rw [show f ∘ x = x by exact Subsingleton.elim _ _]
    simp
  | succ n ih =>
    rw [lint_cons (h.ms hg),lint_cons hg]
    refine le_trans ?_ (h.jac (fun r => ∫⁻ t, g (cons (r,t))))
    refine lintegral_mono fun r => ?_
    simp only [Fin.prod_univ_succ,cons_zero,cons_succ,cons_comp,mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left' (ih (g := fun t => g (cons (f r,t)))
      (hg.comp (cons_ms.comp (measurable_const.prodMk measurable_id)))) _

end Alter
end FH.DT
#print axioms FH.DT.Alter.OK.pi
