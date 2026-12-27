import FH.P84T_Tally
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Wrap
open FH Classical FH.HX.Cu FH.QG.SH.MF
variable {d J : ℕ} {V : Box} {G H : FHG.Graph} {S : Set ℝ} {L ℓ : List Ev}
  {α : Type} [Fintype α] {X Y : α → Pay} {q : ℝ≥0∞}

def exclusions (J : ℕ) (V : Box) (G H : FHG.Graph) := insert (P84A.reduceTime J V.t1)
  (Set.range (fun v => (G.node v).time) ∪ Set.range (fun v => (H.node v).time))

theorem small : (exclusions J V G H).Countable :=
  ((Set.countable_range _).union (Set.countable_range _)).insert _

theorem Clean.generic (h : Clean J (exclusions J V G H) ℓ) :
    P84A.Generic J V G ℓ ∧ P84A.Generic J V H ℓ := by
  have a : ∀ y ∈ ℓ, y.1 ≠ P84A.reduceTime J V.t1 :=
    fun y m e => h.clear y m (Or.inl e)
  refine ⟨⟨h.open_time,a,?_⟩,⟨h.open_time,a,?_⟩⟩
  · intro y m p b f
    obtain ⟨v,_,e⟩ := List.mem_filterMap.mp b
    exact h.clear y m (Or.inr (Or.inl ⟨v,((timed_spec e).1).symm.trans f.symm⟩))
  intro y m p b f
  obtain ⟨v,_,e⟩ := List.mem_filterMap.mp b
  exact h.clear y m (Or.inr (Or.inr ⟨v,((timed_spec e).1).symm.trans f.symm⟩))

def Piece (d J : ℕ) (V : Box) (S : Set ℝ) (X Y : Pay) (L : List Ev) :=
  ∃ W Z, Borel W ∧ Borel Z ∧ Compare d J V S X Y L W Z

theorem zero_piece {A B : Pay} (h : ∀ I ℓ, P84A.MixT d J V L I ℓ → Clean J S ℓ → A ℓ = 0) :
    Piece d J V S A B L :=
  ⟨_,_,fun _ _ => measurable_const,fun _ _ => measurable_const,null h⟩

theorem gather (p : ∀ j, Piece d J V S (X j) (fun ℓ => q * Y j ℓ) L) :
    ∃ W Z, Compare d J V S (fun ℓ => ∑ j,X j ℓ) (fun ℓ => q * ∑ j,Y j ℓ) L W Z := by
  unfold Piece at p
  choose W Z mw mz h using p
  refine ⟨fun I => ∑ j, W j I,fun I => ∑ j,Z j I,?_,?_,?_⟩
  · rw [mass_finite V W mw,mass_finite V Z mz]
    exact Finset.sum_le_sum fun j _ => (h j).bill
  · intro n t f ht a
    obtain ⟨j,_,b⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    exact (h j).support n t f ht b
  intro I ℓ m b
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => ((h j).compare I ℓ m b).1,
    Finset.sum_le_sum fun j _ => ((h j).compare I ℓ m b).2⟩

#print axioms small
#print axioms Clean.generic
#print axioms zero_piece
#print axioms gather
end P84T.Wrap
