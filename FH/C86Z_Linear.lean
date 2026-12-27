/-
H.8(a). Exact jet of a linear insertion and of a density exposure.
The finite source may have arbitrary other coordinates, including events.
-/
import FH.C86Z_Unique

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α X T : Type} [Fintype α]

/-- A single first derivative in slot i. -/
def atom (i : Fin 4) (a : α) (z : ℂ) : Jet α := fun u =>
  if update vacant i (some a) = u then z else 0

/-- Differential of a linear functional, replicated once per slot. -/
def linear (f : α → ℂ) : Jet α := ∑ i : Fin 4, ∑ a, atom i a (f a)

omit [Fintype α] in
private theorem atom_leg (i j : Fin 4) (a b : α) (z : ℂ) (u : Slot α) (hi : u i = none) :
    atom j b z (update u i (some a)) =
      if j = i ∧ b = a ∧ u = vacant then z else 0 := by
  have he : update vacant j (some b) = update u i (some a) ↔ j = i ∧ b = a ∧ u = vacant := by
    constructor
    · intro h
      have hji : j = i := by
        by_contra e
        have := congrFun h i
        simp [Ne.symm e, vacant] at this
      subst j
      refine ⟨rfl, by simpa using congrFun h i, ?_⟩
      funext k
      by_cases hk : k = i
      · subst k; exact hi
      · simpa [hk] using (congrFun h k).symm
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  simp only [atom, he]

@[simp] theorem zero_linear (f : α → ℂ) : Jet.zeroProbe (linear f) = 0 := by
  change linear f vacant = 0
  simp only [linear, Jet.sum_cf]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
  have h : update vacant i (some a) ≠ vacant := by
    intro e; simpa [vacant] using congrFun e i
  exact if_neg h

theorem linear_leg (f : α → ℂ) (u : Slot α) (i : Fin 4) (hi : u i = none) (a : α) :
    linear f (update u i (some a)) = if u = vacant then f a else 0 := by
  simp only [linear, Jet.sum_cf, atom_leg _ _ _ _ _ _ hi]
  by_cases he : u = vacant <;> simp [he, ite_and]

theorem logCov_linear [Fintype X] (v : X → α) (f : α → ℂ) :
    LogCov v (∑ x, f (v x)) (linear f) := by
  intro i
  ext u
  by_cases hu : u = vacant
  · subst u
    have hi : (vacant : Slot α) i = none := rfl
    simp [hi, linear_leg _ _ _ hi]
  by_cases hi : u i = none
  · simp [hi, hu, linear_leg _ _ _ hi]
  · simp [hi, hu]

theorem linear_add (f g : α → ℂ) : linear (f + g) = linear f + linear g := by
  unfold linear
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ext u
  simp [atom, ite_add_ite]

theorem mass_linear (f : α → ℂ) : Jet.mass (linear f) ≤ 4 * ∑ a, ‖f a‖ := by
  have he i a : Jet.mass (atom i a (f a)) = ‖f a‖ := by
    simp [Jet.mass, atom, apply_ite norm]
  have h i : Jet.mass (∑ a, atom i a (f a)) ≤ ∑ a, ‖f a‖ := by
    simpa only [he] using Jet.mass_sum Finset.univ (fun a => atom i a (f a))
  refine (Jet.mass_sum _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp [nsmul_eq_mul]

/-- Exponential exposure of a fixed charge record f at background p. -/
def weight (f p : α → ℂ) : Jet α :=
  Jet.base (Complex.exp (∑ a, p a * f a)) * expJ (linear f)

@[simp] theorem zero_weight (f p : α → ℂ) :
    Jet.zeroProbe (weight f p) = Complex.exp (∑ a, p a * f a) := by
  simp [weight]

theorem weight_add (f g p : α → ℂ) : weight (f + g) p = weight f p * weight g p := by
  simp only [weight, Pi.add_apply, linear_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add, Jet.base_product, expJ_add]
  ring

theorem cov_weight [Fintype X] (v : X → α) (f p : α → ℂ) :
    Cov v (∑ x, f (v x)) (weight f p) :=
  (logCov_linear v f).exp.scale _

theorem weight_translate [Fintype X] [Fintype T] (v : T → X → α)
    (p f : α → ℂ) (w : T → ℂ) :
    weight f (translate v p w) =
      Jet.base (Complex.exp (∑ t, w t * ∑ x, f (v t x))) * weight f p := by
  rw [weight, translate_pair, Complex.exp_add, Jet.base_product, weight]
  ring

#print axioms zero_linear
#print axioms linear_leg
#print axioms logCov_linear
#print axioms linear_add
#print axioms mass_linear
#print axioms zero_weight
#print axioms weight_add
#print axioms cov_weight
#print axioms weight_translate
end FH.C86Z
