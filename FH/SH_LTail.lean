/-
  A summable deletion bound on a single integer column at any stopping length.
-/
import FH.SH_QLocal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ}

namespace Thin

def tail (s : ℝ) (k : ℕ) := (s/(s+k))^2

theorem tail_step (hs : 1 ≤ s) (k : ℕ) :
    tail s k + 2*s^2/(s+(k+1:ℕ)) ≤ 2*s^2/(s+k) := by
  have h : 0 < s := by linarith
  unfold tail
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem tail_sum (hs : 1 ≤ s) (n : ℕ) :
    (∑ i ∈ Finset.range n, tail s i) + 2*s^2/(s+n) ≤ 2*s := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_add,Nat.cast_zero,add_zero]
    have : 0 < s := by linarith
    exact le_of_eq (by field_simp)
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc]
    exact (add_le_add_left (tail_step hs n) _).trans ih

theorem on_ray (hs : 1 ≤ s) (f : ι → ℕ) (hi : Set.InjOn f I) :
    ∑ i ∈ I, tail s (f i) ≤ 2*s := by
  classical
  rw [← Finset.sum_image hi]
  let N := (I.image f).sup id + 1
  have he : I.image f ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hk))
  have hh := Finset.sum_le_sum_of_subset_of_nonneg he
    (fun k _ _ => show 0 ≤ tail s k from sq_nonneg _)
  exact hh.trans ((le_add_of_nonneg_right (by positivity)).trans (tail_sum hs N))

def gap (p q : Pos) : ℕ := (q.1-p.1).natAbs

theorem column (hs : 1 ≤ s) (h : ∀ q ∈ S, q.2 = p.2) :
    ∑ q ∈ S, tail s (gap p q) ≤ 4*s := by
  classical
  let g := fun q : Pos => p.1 ≤ q.1
  have hp : Set.InjOn (gap p) (S.filter g) := by
    intro q hq r hr he
    obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
    unfold g at hq' hr'
    unfold gap at he
    exact Prod.ext (by omega) ((h q hq).trans (h r hr).symm)
  have hn : Set.InjOn (gap p) (S.filter fun q => ¬ g q) := by
    intro q hq r hr he
    obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
    unfold g at hq' hr'
    unfold gap at he
    exact Prod.ext (by omega) ((h q hq).trans (h r hr).symm)
  have he := add_le_add (on_ray hs (gap p) hp) (on_ray hs (gap p) hn)
  rw [Finset.sum_filter_add_sum_filter_not] at he
  exact he.trans_eq (by ring)

end Thin

#print axioms Thin.column
end FH.QG.SH.MF.Tr
