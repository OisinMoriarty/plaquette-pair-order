/-
FH.E9_Lines. Integration in the line parameter and the base point.
-/
import FH.E9_Segment
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}

theorem int_cont_box (h : Continuous f) (s : ℝ) (x : V) : IntegrableOn f (Qs s x) := by
  rw [box_ball]
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

theorem int_prod_box {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [SFinite μ] {D : Set X}
    (k : IsCompact D) {g : V → X → ℝ} (h : Continuous (Function.uncurry g)) (s : ℝ) (x : V) :
    Integrable (Function.uncurry g) ((volume.restrict (Qs s x)).prod (μ.restrict D)) := by
  rw [Measure.prod_restrict,box_ball]
  exact (h.continuousOn.integrableOn_compact ((isCompact_closedBall x s).prod k)).mono_set
    (Set.prod_mono_left Metric.ball_subset_closedBall)

theorem line_integral (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) (hv : ‖v‖ + s ≤ R)
    (x : V) :
    (∫ y in Qs s x, ∫ t in unitI, f (y+t • v)) ≤ ∫ y in Qs R x, f y := by
  let g := fun (y : V) (t : ℝ) => f (y+t • v)
  have b : Continuous (Function.uncurry g) :=
    hf.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have e := int_prod_box (μ:=volume) (D:=unitI) isCompact_Icc b s x
  rw [integral_integral_swap e]
  have c : (∫ _ in unitI, (∫ y in Qs R x, f y)) = ∫ y in Qs R x, f y := by
    rw [setIntegral_const,show volume.real unitI = 1 by simp [unitI],one_smul]
  refine le_trans ?_ (le_of_eq c)
  refine setIntegral_mono_on e.integral_prod_right continuous_const.integrableOn_Icc
    measurableSet_Icc fun t ht => ?_
  unfold g
  rw [translate_int]
  have d : ‖t • v‖ + s ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    nlinarith only [hv,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)]
  exact setIntegral_mono_set (int_cont_box hf R x)
    (Eventually.of_forall hn) (move_sub d x).eventuallyLE

def diff (f : V → ℝ) (v : V) (y : V) := f (y+v) - f y

theorem smooth_diff (hf : Smooth f) (hv : ‖v‖ + s ≤ R) (x : V) :
    mass₂ (Qs s x) (diff f v) ≤ sq v * en (Qs R x) (grad f) := by
  have c : Continuous fun y => sq (grad f y) := sq_cont.comp (grad_cont' hf)
  have d : Continuous (diff f v) :=
    (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
  have k := line_integral c (fun _ => sq_nn _) hv x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (sq_nn _))
  have b : Continuous (Function.uncurry (fun (y : V) (t : ℝ) => sq (grad f (y+t • v)))) :=
    c.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  rw [←integral_const_mul]
  exact integral_mono (cont_box d s x).isq
    ((int_prod_box (μ:=volume) (D:=unitI) isCompact_Icc b s x).integral_prod_left.const_mul _)
    fun y => along_sq hf y v

#print axioms smooth_diff
end FHE.Interior
