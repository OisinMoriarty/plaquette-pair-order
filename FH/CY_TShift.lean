/-
A potential on sites grades the hopping matrices. The grading can be chosen separately for each trial box.
-/
import FH.CY_Common
import FH.R6_Flw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.P FH.R6 Matrix
open scoped Matrix
variable {D₀ : Local} {s : FHG.Shape} {X Y : Finset s.V}
  {A B : M1 s} {U V : M2 s} {L : s.V → ℝ} {x y z : ℝ}
  {v : Fin 3 → ℝ}

def Shift {ι : Type*} (w : ι → ℝ) (x : ℝ) (A : Matrix ι ι ℂ) : Prop :=
  ∀ a b, A a b ≠ 0 → w a - w b = x

section
variable {ι : Type*} {w : ι → ℝ} {C D : Matrix ι ι ℂ}

theorem Shift.zero : Shift w x 0 := fun _ _ h => absurd rfl h

theorem Shift.neg (h : Shift w x C) : Shift w x (-C) :=
  fun _ _ p => h _ _ fun q => p (by rw [neg_apply,q,neg_zero])

theorem Shift.add (h : Shift w x C) (k : Shift w x D) : Shift w x (C+D) := by
  intro a b p
  by_cases q : C a b = 0
  · exact k _ _ fun z => p (by rw [add_apply,q,z,add_zero])
  exact h _ _ q

theorem Shift.sub (h : Shift w x C) (k : Shift w x D) : Shift w x (C-D) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Shift.coeff (r : ℂ) (h : Shift w x C) : Shift w x (r • C) :=
  fun _ _ p => h _ _ fun q => p (by rw [smul_apply,q,smul_zero])

theorem Shift.sum {α : Type*} (S : Finset α) {f : α → Matrix ι ι ℂ}
    (h : ∀ i, Shift w x (f i)) : Shift w x (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero
  | insert i S hi ih => rw [Finset.sum_insert hi];exact (h _).add ih

theorem Shift.star (h : Shift w x C) : Shift w (-x) Cᴴ := by
  intro a b p
  have e := h b a fun z => p (by rw [conjTranspose_apply,z,star_zero])
  linarith

theorem Shift.one [DecidableEq ι] : Shift w 0 1 := by
  intro a b h
  have : a = b := by by_contra q;exact h (one_apply_ne q)
  rw [this,sub_self]

theorem Shift.mul [Fintype ι] (h : Shift w x C) (k : Shift w y D) :
    Shift w (x+y) (C*D) := by
  intro a b p
  rw [mul_apply] at p
  obtain ⟨i,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  rw [← h a i (left_ne_zero_of_mul e),← k i b (right_ne_zero_of_mul e)]
  ring

theorem Shift.left [Fintype ι] (h : Shift w x C) (k : Shift w 0 D) :
    Shift w x (D*C) := by simpa using k.mul h

theorem Shift.right [Fintype ι] (h : Shift w x C) (k : Shift w 0 D) :
    Shift w x (C*D) := by simpa using h.mul k

end

def moment (L : s.V → ℝ) (α : s.V → Loc) := ∑ a, L a * nup (α a)
def doubled (L : s.V → ℝ) (α : (s.V → Loc) × (s.V → Loc)) :=
  moment (s:=s) L α.1 + moment (s:=s) L α.2

theorem site (h : SC A) : Shift (moment (s:=s) L) 0 A := by
  intro a b p
  unfold moment
  simp only [h a b p, sub_self]

theorem Shift.first (h : Shift (moment (s:=s) L) x A) :
    Shift (doubled (s:=s) L) x (l1 A) := by
  intro a b p
  change A a.1 b.1 * (1 : M1 s) a.2 b.2 ≠ 0 at p
  have q : a.2 = b.2 := by by_contra h;exact right_ne_zero_of_mul p (one_apply_ne h)
  unfold doubled
  rw [q,add_sub_add_right_eq_sub]
  exact h _ _ (left_ne_zero_of_mul p)

theorem Shift.second (h : Shift (moment (s:=s) L) x A) :
    Shift (doubled (s:=s) L) x (l2 A) := by
  intro a b p
  change (1 : M1 s) a.1 b.1 * A a.2 b.2 ≠ 0 at p
  have q : a.1 = b.1 := by by_contra h;exact left_ne_zero_of_mul p (one_apply_ne h)
  unfold doubled
  rw [q,add_sub_add_left_eq_sub]
  exact h _ _ (right_ne_zero_of_mul p)

theorem Shift.dbl (h : Shift (moment (s:=s) L) x A) :
    Shift (doubled (s:=s) L) x (tw2 s A) := h.first.add h.second

#print axioms Shift.dbl
end FH.CY
