/-
A primitive diagram and its stability under disjoint cell unions.
-/
import FH.Wire_Atoms
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

theorem letter_src {s : FHG.Shape} (l : Lt s) :
    l.src = 0 ∨ l.src = 1 ∨ l.src = -1 := by
  rcases l with a | p | e | p | p | p | p | p
  all_goals first | exact .inl rfl | skip
  right
  change (if p.2 then 1 else -1 : ℤ) = 1 ∨ (if p.2 then 1 else -1 : ℤ) = -1
  split_ifs <;> simp

theorem Batch.diagram (B : Batch b ε hor d J) (hD : D.Good) (h : B.Regular) : Diagram B.G := by
  constructor
  · rw [B.atom_set,B.atom_load]
    exact (B.assemble hD h).convert (Finset.Subset.refl _) rfl (B.covered h)
  · intro x t a b a' b' s s' hm hm'
    obtain ⟨i,_,hi⟩ := B.un_mem hm
    obtain ⟨j,_,hj⟩ := B.un_mem hm'
    have e : B.t i = B.t j := (MkB.un.inj hi).2.1.trans (MkB.un.inj hj).2.1.symm
    obtain rfl := B.cfg.2.1.2.injective (show B.ω.2 i = B.ω.2 j from congrArg Subtype.val e)
    exact hi.symm.trans hj
  · intro m hm
    cases m with
    | ps | ed => exact .inl rfl
    | un x t a a' s =>
      obtain ⟨k,_,he⟩ := B.un_mem hm
      rw [← he]
      exact letter_src (B.ω.1.2.1 k).1

theorem nil : Diagram (∅ : Finset (MkB d J)) := by
  refine ⟨?_,by simp,by simp⟩
  simpa [load,heads,atoms] using zero_route (∅ : Finset (MkB d J))

variable {F : Finset (MkB d J)}

theorem Diagram.append (h : Diagram G) (h' : Diagram F)
    (hd : ∀ p ∈ G, ∀ q ∈ F, p.cell ≠ q.cell) : Diagram (G ∪ F) := by
  have h₀ : Disjoint G F := Finset.disjoint_left.mpr fun _ hp hq => hd _ hp _ hq rfl
  have h₁ : Disjoint (atoms G) (atoms F) :=
    h₀.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have h₂ : Disjoint (heads G) (heads F) :=
    h₀.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have hm : atoms (G ∪ F) = atoms G ∪ atoms F := Finset.filter_union .. 
  have hh : heads (G ∪ F) = heads G ∪ heads F := Finset.filter_union ..
  constructor
  · rw [load,hm,hh,Finset.sum_union h₁,Finset.card_union_of_disjoint h₂]
    exact (h.route.extend Finset.subset_union_left).add (h'.route.extend Finset.subset_union_right)
  · intro x t a b a' b' s s' hp hq
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact h.unique _ _ _ _ _ _ _ _ hp hq
    · exact (hd _ hp _ hq rfl).elim
    · exact (hd _ hq _ hp rfl).elim
    · exact h'.unique _ _ _ _ _ _ _ _ hp hq
  · exact fun m hm => (Finset.mem_union.mp hm).elim (h.src _) (h'.src _)

theorem diagrams {ι : Type*} {I : Finset ι} {L : ι → Finset (MkB d J)}
    (h : ∀ i ∈ I, Diagram (L i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p ∈ L i, ∀ q ∈ L j, p.cell ≠ q.cell) :
    Diagram (I.biUnion L) := by
  induction I using Finset.induction_on with
  | empty => simpa using (nil (d:=d) (J:=J))
  | insert i I hi ih =>
    rw [Finset.biUnion_insert]
    have sub : I ⊆ insert i I := Finset.subset_insert _ _
    refine (h i (Finset.mem_insert_self ..)).append
      (ih (fun j hj => h _ (sub hj)) (fun j hj k hk => hd _ (sub hj) _ (sub hk))) ?_
    intro p hp q hq
    obtain ⟨j,hj,hq⟩ := Finset.mem_biUnion.mp hq
    exact hd i (Finset.mem_insert_self ..) j (sub hj) (fun he => hi (he ▸ hj)) _ hp _ hq
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.diagram
#print axioms FH.RiskH.Wire.diagrams

