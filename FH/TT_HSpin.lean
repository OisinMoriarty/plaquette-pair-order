/-
TT: copy of FH.CY_HSpin with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
The affine clock change on a fixed cut. Its inverse and Jacobian also hold off the ordered chamber.
-/
import FH.CY_HIndex
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

def spinOffset (c : Fin (J+1)) (j : Fin (n+1)) (i : Fin n) : ℝ :=
  if i.val < (other j).val then -(c.val : ℝ) else (other c).val

def spin (c : Fin (J+1)) (j : Fin (n+1)) (u : Fin n → ℝ) : Fin n → ℝ :=
  (u ∘ (advance j).symm) + spinOffset c j

theorem spin_preserving (c : Fin (J+1)) (j : Fin (n+1)) :
    MeasurePreserving (spin c j) volume volume :=
  (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (spinOffset c j)).comp
    (FH.HX.Sh.perm_mp (advance j).symm)

theorem spin_reindex (c : Fin (J+1)) (j : Fin (n+1)) (u : Fin n → ℝ) (i : Fin n) :
    spin c j u (advance j i) = u i + if j.val ≤ i.val then -(c.val:ℝ) else (other c).val := by
  simp only [spin,Pi.add_apply,Function.comp_apply,Equiv.symm_apply_apply,spinOffset,advance_iff]

theorem spin_back (c : Fin (J+1)) (j : Fin (n+1)) (u : Fin n → ℝ) :
    spin (other c) (other j) (spin c j u) = u := by
  funext i
  change spin (other c) (other j) (spin c j u) i = _
  rw [spin,Pi.add_apply,spinOffset,other_other,other_other,advance_other,Equiv.symm_symm,
    Function.comp_apply,spin_reindex]
  by_cases h : j.val ≤ i.val
  · rw [if_pos h,if_neg (not_lt_of_ge h)];ring
  rw [if_neg h,if_pos (lt_of_not_ge h)];ring

theorem Slice.clock (h : Slice c j u) (i : Fin n) :
    spin c j u (advance j i) = turn c (u i) := by
  rw [spin_reindex]
  by_cases v : j.val ≤ i.val
  · rw [if_pos v,h.right v,sub_eq_add_neg]
  rw [if_neg v,h.left (lt_of_not_ge v)]

theorem Slice.spin (h : Slice c j u) : Slice (other c) (other j) (spin c j u) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := (advance j).surjective i
    rw [h.clock]
    have hh := turn_mem c (h.range i)
    exact ⟨((h.good.2 i).turn c).pos hh.1,hh.2⟩
  · intro i k
    obtain ⟨i,rfl⟩ := (advance j).surjective i
    obtain ⟨k,rfl⟩ := (advance j).surjective k
    intro hi
    rw [h.clock,h.clock]
    exact h.mono hi
  · intro i
    obtain ⟨i,rfl⟩ := (advance j).surjective i
    rw [h.clock];exact (h.good.2 i).turn c
  intro i
  obtain ⟨i,rfl⟩ := (advance j).surjective i
  rw [h.clock,turn_left c (h.range i),advance_iff,← not_lt,← not_lt]
  exact not_congr (h.cut i)

#print axioms spin_preserving
#print axioms Slice.spin
end FH.CY.GT
