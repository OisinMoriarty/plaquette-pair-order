/-
The sign of a permutation of sites with assigned fermion parities.
-/
import FH.CT_Matrix
import FH.PC_A6
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {S : Type} [Fintype S] {o : S → ℕ} {e : S ≃ S}

def reversePairs (o : S → ℕ) (e : S ≃ S) (a b : S → ZMod 2) : ZMod 2 :=
  ∑ x, ∑ y, if o y < o x ∧ o (e x) < o (e y) then a x * b y else 0

def inversions (o : S → ℕ) (e : S ≃ S) (a : S → ZMod 2) :=
  reversePairs o e a a

def precedence (o : S → ℕ) (a b : S → ZMod 2) : ZMod 2 :=
  ∑ x, ∑ y, if o y < o x then a x * b y else 0

theorem reverse_left (o : S → ℕ) (e : S ≃ S) (a b c : S → ZMod 2) :
    reversePairs o e (a+b) c = reversePairs o e a c + reversePairs o e b c := by
  simp only [reversePairs,Pi.add_apply,add_mul,ite_add_zero,Finset.sum_add_distrib]

theorem reverse_right (o : S → ℕ) (e : S ≃ S) (a b c : S → ZMod 2) :
    reversePairs o e a (b+c) = reversePairs o e a b + reversePairs o e a c := by
  simp only [reversePairs,Pi.add_apply,mul_add,ite_add_zero,Finset.sum_add_distrib]

theorem reversal (ho : Function.Injective o) (e : S ≃ S) (a b : S → ZMod 2) :
    reversePairs o e a b + reversePairs o e b a = precedence o a b + precedence (o ∘ e) a b := by
  unfold reversePairs precedence
  rw [Finset.sum_comm (f:=fun x y => if o y < o x ∧ o (e x) < o (e y)
    then b x * a y else 0),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst y; simp
  have h₁ := ho.ne h
  have h₂ := ho.ne (e.injective.ne h)
  simp only [Function.comp_apply,mul_comm (b y)]
  rcases lt_or_gt_of_ne h₁ with v|v <;> rcases lt_or_gt_of_ne h₂ with w|w <;>
    simp [v,w,v.not_gt,w.not_gt,CharTwo.add_self_eq_zero]

theorem inversions_add (ho : Function.Injective o) (e : S ≃ S) (a b : S → ZMod 2) :
    inversions o e (a+b) = inversions o e a + inversions o e b +
      (precedence o a b + precedence (o ∘ e) a b) := by
  unfold inversions
  rw [reverse_left,reverse_right,reverse_right,← reversal ho e]
  abel

#print axioms inversions_add
end FH.CY.GT
