/-
FH.R6_Msr: measurability for the kernels of `pmC`: the occupation of a region (`ocR_measR`), the constraints inside a cube (`Kin_meas`), the interior weight (`Din_meas`), the sorted list as a function of times in any space (`skt_m`). No axioms, no `sorry`.
-/
import FH.R6_Net
import FH.PD_Mes
import FH.R6_Can
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PD (dec_m fun_fac ex_sort skt_unique mkH_of hs_mk)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
open Classical in
theorem ocR_measR (S : Pl d → ℝ → Prop) (hS : ∀ x, MeasurableSet {t | S x t}) : Measurable fun ω : Hs d => ocR J ω S := by
  refine hs_meas fun c => ?_
  unfold ocR
  refine Finset.measurable_sum _ fun x _ => ?_
  have jm : Measurable fun p : (Fin c.1 → ℝ) × ℝ => ((vl (⟨c, p.1⟩ : Hs d) x p.2).n : ℝ) := by
    refine fun_fac (β := Fin c.1 → Bool) (v := fun p i => decide (p.1 i ≤ p.2)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd)) fun p p' e => ?_
    simp only [funext_iff, decide_eq_decide] at e
    unfold vl; simp only [e]
  have jm' : Measurable fun p : (Fin c.1 → ℝ) × ℝ => if S x p.2 then ((vl (⟨c, p.1⟩ : Hs d) x p.2).n : ℝ) else 0 := Measurable.ite (measurable_snd (hS x)) jm measurable_const
  simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg J)]
  exact (jm'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0:ℝ) J))).measurable
lemma reg_meas (Q : Box) (x : Pl d) : MeasurableSet {t : ℝ | inS Q x ∧ inT Q J t} := (MeasurableSet.const _).inter (inT_meas Q)
/-- letters as functions of the times -/
lemma vl_mm (c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d))) (x : Pl d) (a : ℝ) (l : Letter) : MeasurableSet {t : Fin c.1 → ℝ | vl (⟨c, t⟩ : Hs d) x a = l} := by
  refine set_fac (β := Fin c.1 → Bool) (v := fun t i => decide (t i ≤ a)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_le (measurable_pi_apply i) measurable_const)) fun t t' e => ?_
  simp only [funext_iff, decide_eq_decide] at e
  unfold vl; simp only [e]
lemma vm_mm (c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d))) (x : Pl d) (a : ℝ) (l : Letter) : MeasurableSet {t : Fin c.1 → ℝ | vm (⟨c, t⟩ : Hs d) x a = l} := by
  refine set_fac (β := Fin c.1 → Bool) (v := fun t i => decide (t i < a)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_lt (measurable_pi_apply i) measurable_const)) fun t t' e => ?_
  simp only [funext_iff, decide_eq_decide] at e
  unfold vm; simp only [e]
lemma cons_meas (S : Pl d → ℝ → Prop) (hS : ∀ x, MeasurableSet {t | S x t}) : MeasurableSet {ω : Hs d | Cons ω S} := by
  refine hs_set fun c => ?_
  have e : ∀ (i : Fin c.1) (x : Pl d) (l : Letter), MeasurableSet {t : Fin c.1 → ℝ | vm (⟨c, t⟩ : Hs d) x (t i) = l} := fun i x l => by
    refine set_fac (β := Fin c.1 → Fin c.1 → Bool) (v := fun t i j => decide (t i < t j)) (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => dec_m (mlt i j)) fun t t' e => ?_
    simp only [funext_iff, decide_eq_decide] at e
    unfold vm; simp only [e]
  have h := mall fun i : Fin c.1 => mall fun x : Pl d => mall fun p : Letter × Letter => mimp (tu (c.2.2 i) x = some p) (mim ((measurable_pi_apply i) (hS x)) (e i x p.1))
  exact h
lemma vl_ms (x : Pl d) (a : ℝ) (l : Letter) : MeasurableSet {ω : Hs d | vl ω x a = l} := hs_set fun c => vl_mm c x a l
lemma vm_ms (x : Pl d) (a : ℝ) (l : Letter) : MeasurableSet {ω : Hs d | vm ω x a = l} := hs_set fun c => vm_mm c x a l
lemma clo_ms (x : Pl d) (a : ℝ) : MeasurableSet {ω : Hs d | vl ω x a = ω.1.2.1 x} := hs_set fun c => vl_mm c x a (c.2.1 x)
theorem Kin_meas (Q : Box) (w0 w1 : Pl d → Letter) : MeasurableSet {ω : Hs d | Kin Q J w0 w1 ω} :=
  mand (cons_meas _ (reg_meas Q)) (mand (mall fun x => mimp _ (mand (vl_ms x _ _) (vm_ms x _ _))) (mall fun x => mimp _ (clo_ms x _)))
open Classical in
/-- products over the interior actions -/
lemma prod_meas (Q : Box) (f h : Ac d → ℝ) : Measurable fun ω : Hs d => ∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then f (ω.1.2.2 i) else h (ω.1.2.2 i) := by
  refine hs_meas fun c => ?_
  show Measurable fun t : Fin c.1 → ℝ => ∏ i : Fin c.1, if inA Q J (t i, c.2.2 i) then f (c.2.2 i) else h (c.2.2 i)
  refine Finset.measurable_prod _ fun i _ => ?_
  have mi : Measurable fun t : Fin c.1 → ℝ => t i := measurable_pi_apply i
  have m1 : MeasurableSet {t : Fin c.1 → ℝ | inT Q J (t i)} := mi (inT_meas (J := J) Q)
  exact Measurable.ite (mand m1 (MeasurableSet.const (∀ u ∈ uo (c.2.2 i), inS Q u.1))) measurable_const measurable_const
theorem Din_meas (P : Params) (g : ℝ) (Q : Box) : Measurable (Din P g Q J : Hs d → ℝ≥0∞) := by
  have a := prod_meas (d := d) (J := J) Q (am P g) (fun _ => 1)
  have b : Measurable fun ω : Hs d => Real.exp (P.τ * P.μ * ocR J ω fun x t => inS Q x ∧ inT Q J t) := Real.measurable_exp.comp ((ocR_measR _ (reg_meas Q)).const_mul _)
  have c := Measurable.mul (M := ℝ) a b
  exact ENNReal.measurable_ofReal.comp c
/-- the sorted list of actions with times that are measurable functions -/
lemma skt_m {β : Type*} [MeasurableSpace β] {m : ℕ} (α : Pl d → Letter) (τ : Fin m → β → ℝ) (hτ : ∀ i, Measurable (τ i)) (a : Fin m → Ac d) : Measurable fun t : β => mkH α (skt (List.ofFn fun i => (τ i t, a i))) := by
  have h := FH.PD.skt_ofFn_meas α (fun i (t : Fin m → ℝ) => t i) (fun i => measurable_pi_apply i) a
  exact h.comp (measurable_pi_lambda (fun t i => τ i t) hτ)
end FH.R6
#print axioms FH.R6.ocR_measR
#print axioms FH.R6.Kin_meas
#print axioms FH.R6.Din_meas
#print axioms FH.R6.skt_m
