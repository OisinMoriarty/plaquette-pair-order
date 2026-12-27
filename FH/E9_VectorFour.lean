/-
FH.E9_VectorFour. Fourth-order control of vector fields in three dimensions.
-/
import FH.E9_Loss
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
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

structure L4v (U : Set V) (P : V → V) : Prop where
  meas : Measurable P
  int : IntegrableOn (fourth P) U

theorem L4v.mono (h : L4v U P) (e : W ⊆ U) : L4v W P :=
  ⟨h.meas,h.int.mono_set e⟩

theorem L4v.mass (h : L4v U P) (e : W ⊆ U) : en₄ W P ≤ en₄ U P :=
  setIntegral_mono_set h.int (Eventually.of_forall (fourth_pos _)) e.eventuallyLE

theorem L4v.square (h : L4v U P) : L2s U (fun y => sq (P y)) :=
  L2s.of_sq (sq_cont.measurable.comp h.meas) h.int

theorem cont_L4v (h : Continuous P) (R : ℝ) (x : V) : L4v (Qs R x) P :=
  ⟨h.measurable,int_cont_box (fourth_cont h) R x⟩

theorem fourth_meas (hp : Measurable P) : Measurable (fourth P) :=
  (sq_cont.measurable.comp hp).pow_const _

theorem L4v.of_comp (h : ∀ i, Four U (fun y => P y i)) : L4v U P := by
  have m := measurable_pi_lambda _ (fun i => (h i).meas)
  have i := integrable_finset_sum Finset.univ fun j _ => (h j).int
  refine ⟨m,(i.const_mul 3).mono' (fourth_meas m).aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (fourth_pos _ _)]
    exact sq_four _

theorem L4v.sub (h : L4v U P) (k : L4v U J) : L4v U (fun y => P y-J y) := by
  have m := h.meas.sub k.meas
  refine ⟨m,((h.int.add k.int).const_mul 8).mono' (fourth_meas m).aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (fourth_pos _ _)]
    simpa only [sq_neg',←sub_eq_add_neg] using quad_four (P y) (-J y)

def VFourLim (U : Set V) (S : ℕ → V → V) (P : V → V) :=
  ∀ i, FourLim U (fun n y => S n y i) (fun y => P y i)

theorem VFourLim.lim (h : VFourLim U S P) : L4v U P := L4v.of_comp fun i => (h i).lim
theorem VFourLim.seq (h : VFourLim U S P) (n : ℕ) : L4v U (S n) :=
  L4v.of_comp fun i => (h i).seq n

theorem VFourLim.loss (h : VFourLim U S P) :
    Vanish U (fun n => fourth (fun y => S n y-P y)) := by
  apply (Vanish.sum (fun i => (h i).loss) Finset.univ).control 3
  · exact fun n => fourth_meas ((h.seq n).meas.sub h.lim.meas)
  · exact fun _ => fourth_pos _
  · exact fun n y => sq_four (S n y - P y)

#print axioms VFourLim.loss
end FHE.Interior
