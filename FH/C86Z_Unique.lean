/-
H.8(a). A jet is determined by its constant and its labelled partials.
This gives the exact exponential product law in the square-free ring.
-/
import FH.C86Z_Shift

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α : Type} [Fintype α] {A B : Jet α}

theorem constant_of_hit_zero (h : ∀ (a : α) i, hit (fun _ : Unit => a) i A = 0) :
    A = Jet.base (Jet.zeroProbe A) := by
  ext u
  by_cases he : u = vacant
  · subst u
    rw [Jet.base_cf, if_pos rfl]
    rfl
  rw [Jet.base_cf, if_neg he]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt supp_eq_empty.mp he)
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (mem_supp.mp hi)
  have e := congrArg (fun D : Jet α => D (update u i none)) (h a i)
  simpa [← ha] using e

theorem ext_hit (h0 : Jet.zeroProbe A = Jet.zeroProbe B)
    (h : ∀ (a : α) i, hit (fun _ : Unit => a) i A = hit (fun _ : Unit => a) i B) :
    A = B := by
  have e := constant_of_hit_zero (A := A - B) (by
    intro a i
    rw [map_sub, h a i, sub_self])
  rw [map_sub, h0, sub_self, show (Jet.base 0 : Jet α) = 0 from map_zero Jet.scalar] at e
  exact sub_eq_zero.mp e

private theorem times_exp_neg
    (h0 : Jet.zeroProbe B = Complex.exp (Jet.zeroProbe A))
    (h : ∀ (a : α) i, hit (fun _ : Unit => a) i B =
      blank i B * hit (fun _ : Unit => a) i A) :
    B * expJ (-A) = 1 := by
  apply ext_hit
  · rw [map_mul, h0, zero_expJ, map_neg, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, map_one]
  · intro a i
    rw [hit_mul, hit_expJ, map_neg, h a i, hit_one]
    ring

theorem expJ_mul_neg (A : Jet α) : expJ A * expJ (-A) = 1 :=
  times_exp_neg (zero_expJ A) (fun _ i => hit_expJ _ i A)

/-- Uniqueness of the exponential through order four. -/
theorem expJ_unique
    (h0 : Jet.zeroProbe B = Complex.exp (Jet.zeroProbe A))
    (h : ∀ (a : α) i, hit (fun _ : Unit => a) i B =
      blank i B * hit (fun _ : Unit => a) i A) : B = expJ A := by
  apply left_cancel (A := expJ (-A)) (by rw [zero_expJ]; exact Complex.exp_ne_zero _)
  rw [mul_comm, times_exp_neg h0 h, mul_comm, expJ_mul_neg]

theorem expJ_add (A B : Jet α) : expJ (A + B) = expJ A * expJ B := by
  symm
  apply expJ_unique
  · rw [map_mul, zero_expJ, zero_expJ, map_add, Complex.exp_add]
  · intro a i
    rw [hit_mul, hit_expJ, hit_expJ, map_mul, map_add]
    ring

@[simp] theorem expJ_base (c : ℂ) :
    expJ (Jet.base c : Jet α) = Jet.base (Complex.exp c) := by
  symm
  apply expJ_unique
  · rw [Jet.zeroProbe_base, Jet.zeroProbe_base]
  · intro a i
    rw [hit_base, hit_base, mul_zero]

@[simp] theorem expJ_zero : expJ (0 : Jet α) = 1 := by
  rw [show (0 : Jet α) = Jet.base 0 from (map_zero Jet.scalar).symm, expJ_base, Complex.exp_zero]
  rfl

theorem expJ_sum {ι : Type*} (s : Finset ι) (f : ι → Jet α) :
    expJ (∑ a ∈ s, f a) = ∏ a ∈ s, expJ (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, expJ_add, ih]

#print axioms constant_of_hit_zero
#print axioms ext_hit
#print axioms expJ_mul_neg
#print axioms expJ_unique
#print axioms expJ_add
#print axioms expJ_base
#print axioms expJ_zero
#print axioms expJ_sum
end FH.C86Z
