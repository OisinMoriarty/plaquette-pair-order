/-
FH.E9_Space. Weak pairs with compactly supported perturbations on general domains.
-/
import FH.E9_Properties
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem _root_.FHE.L2s.of_sq (hm : Measurable f)
    (h : IntegrableOn (fun x => f x ^ 2) U) : L2s U f := by
  refine ⟨hm,?_⟩
  have := h.2
  rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at this

theorem _root_.FHE.Test.fun₂ (h : Test U f) : L2s U f :=
  L2s.of_sq h.1.continuous.measurable
    (((h.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_left).integrableOn
      |> fun t => by simpa only [pow_two] using t)

theorem _root_.FHE.Test.gr₂ (h : Test U f) : L2v U (grad f) := by
  refine L2v.of_int (grad_cont' h.1).measurable ?_
  have hcs : HasCompactSupport (grad f) := by
    apply HasCompactSupport.intro (show IsCompact (tsupport f) from h.2.1)
    intro x k
    have m : fderiv ℝ f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun t => k (tsupport_fderiv_subset ℝ t))
    funext i;unfold grad;rw [m];rfl
  exact ((sq_cont.comp (grad_cont' h.1)).integrable_of_hasCompactSupport
    (hcs.comp_left sq_zero')).integrableOn

theorem _root_.FHE.Test.weak₂ (h : Test U f) : W12 U f (grad f) :=
  ⟨h.fun₂,h.gr₂,fun _ k => ibp h.1 k⟩

theorem _root_.FHE.L2s.pair {u v : V → ℝ} (h : L2s U u) (h' : L2s U v) : IntegrableOn (fun x => u x * v x) U := by
  refine Integrable.mono' ((h.isq.add h'.isq).div_const 2) (h.1.mul h'.1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (u x - v x), sq_nonneg (u x + v x)]
theorem _root_.FHE.W12.plus {u v : V → ℝ} {p r : V → V} (h : W12 U u p) (h' : W12 U v r) : W12 U (fun x => u x + v x) fun x => p x + r x := by
  refine ⟨h.fn.add h'.fn, h.gr.add h'.gr, fun η hη i => ?_⟩
  have g1 := hη.gr₂.comp i; have g2 := hη.fun₂
  simp only [add_mul, Pi.add_apply]
  rw [integral_add (h.fn.pair g1) (h'.fn.pair g1), integral_add ((h.gr.comp i).pair g2) ((h'.gr.comp i).pair g2), h.weak η hη i, h'.weak η hη i]; ring
theorem _root_.FHE.W12.times {u : V → ℝ} {p : V → V} (h : W12 U u p) (c : ℝ) : W12 U (fun x => c * u x) fun x => c • p x := by
  refine ⟨h.fn.smul c, h.gr.smul c, fun η hη i => ?_⟩
  simp only [mul_assoc, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_const_mul, h.weak η hη i]; ring
theorem _root_.FHE.W12.minus {u v : V → ℝ} {p r : V → V} (h : W12 U u p) (h' : W12 U v r) : W12 U (fun x => u x - v x) fun x => p x - r x := by
  have := h.plus (h'.times (-1)); simpa [sub_eq_add_neg] using this
theorem css_u {u v : V → ℝ} (hu : L2s U u) (hv : L2s U v) : |∫ x in U, u x * v x| ≤ Real.sqrt (∫ x in U, u x ^ 2) * Real.sqrt (∫ x in U, v x ^ 2) := by
  have sL : ∀ {w : V → ℝ}, L2s U w → L2v U fun x => w x • (Pi.single 0 1 : V) := fun {w} hw => by
    refine ⟨hw.1.smul_const _, lt_of_eq_of_lt (lintegral_congr fun x => ?_) hw.2⟩
    congr 1; simp [sq, Fin.sum_univ_three]
  have := cs (sL hu) (sL hv)
  have e1 : ∀ w : V → ℝ, en U (fun x => w x • (Pi.single 0 1 : V)) = ∫ x in U, w x ^ 2 := fun w => by unfold en; congr 1; funext x; simp [sq, Fin.sum_univ_three]
  have e2 : ip U (fun x => u x • (Pi.single 0 1 : V)) (fun x => v x • (Pi.single 0 1 : V)) = ∫ x in U, u x * v x := by unfold ip; congr 1; funext x; simp [dot, Fin.sum_univ_three]
  rwa [e1, e1, e2] at this
#print axioms FHE.Test.weak₂
#print axioms css_u
end FHE.Interior
