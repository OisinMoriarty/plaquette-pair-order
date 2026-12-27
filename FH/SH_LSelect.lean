/-
  Finite greedy selection with maximum normalized flux first, including ties at the shortest possible depth.
-/
import FH.SH_LLoss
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

theorem select (x a : Pos → ℝ) (J : Pos → Set V3)
    (hx : ∀ p ∈ S, 0 ≤ x p ∧ 1 ≤ a p ∧ a p*min (x p) 1 ≤ B ∧ B ≤ 2*a p*min (x p) 1)
    (hj : ∀ p ∈ S, ∀ q ∈ S, ¬Disjoint (J p) (J q) →
      q.2 = p.2 ∧ (gap p q:ℝ) ≤ a p + a q) :
    ∃ T ⊆ S, (T : Set Pos).PairwiseDisjoint J ∧
      ∑ q ∈ S, hfun (x q) ≤ ∑ p ∈ T, 64*a p*hfun (x p) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,by simp⟩
    obtain ⟨p,hp,hm⟩ := S.exists_max_image x hne
    let keep := fun q => q ≠ p ∧ Disjoint (J p) (J q)
    have hpk : p ∉ S.filter keep := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hsub : S.filter keep ⊆ S := Finset.filter_subset _ _
    have hss : S.filter keep ⊂ S := ⟨hsub,fun h => hpk (h hp)⟩
    obtain ⟨T,ht,hd,he⟩ := ih _ hss (fun q hq => hx q (hsub hq))
      (fun q hq r hr => hj _ (hsub hq) _ (hsub hr))
    have hh : ∑ q ∈ S.filter (fun q => ¬keep q), hfun (x q) ≤ 64*a p*hfun (x p) := by
      refine delete x a (hx p hp).2.1 (hx p hp).2.2.2 ?_
      intro q hq
      obtain ⟨hq,ho⟩ := Finset.mem_filter.mp hq
      refine ⟨(hx q hq).1,hm q hq,(hx q hq).2.1,(hx q hq).2.2.1,?_⟩
      by_cases e : q = p
      · subst q;simp [gap];linarith [(hx p hp).2.1]
      exact hj p hp q hq (fun h => ho ⟨e,h⟩)
    refine ⟨insert p T,Finset.insert_subset hp (ht.trans hsub),?_,?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|h₁ <;> rcases Finset.mem_insert.mp hj with rfl|h₂
      · exact (hij rfl).elim
      · exact (Finset.mem_filter.mp (ht h₂)).2.2
      · exact (Finset.mem_filter.mp (ht h₁)).2.2.symm
      · exact hd h₁ h₂ hij
    · rw [Finset.sum_insert (fun h => hpk (ht h)),add_comm,
        ← Finset.sum_filter_add_sum_filter_not S keep]
      exact add_le_add he hh

end Thin

#print axioms Thin.select
end FH.QG.SH.MF.Tr
