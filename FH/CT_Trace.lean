import FH.CT_Port
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Tags
open Classical

variable {A : Type} {p : Token d J}
lemma see_union {G H : Finset (MkB d J)} :
    See (G ∪ H) p ↔ See G p ∨ See H p := by
  simp only [See,Finset.mem_union,or_and_right,exists_or]
lemma see_bi {f : A → Finset (MkB d J)} {I : Finset A} :
    See (I.biUnion f) p ↔ ∃ i ∈ I, See (f i) p := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.1 hz
    exact ⟨i,hi,z,hz,rfl⟩
  · rintro ⟨i,hi,z,hz,rfl⟩
    exact ⟨z,Finset.mem_biUnion.2 ⟨i,hi,hz⟩,rfl⟩
lemma see_image {f : A → MkB d J} {I : Finset A} :
    See (I.image f) p ↔ ∃ i ∈ I, token (f i) = p := by
  simp only [See,Finset.mem_image]
  exact ⟨fun ⟨_,⟨i,hi,e⟩,h⟩ => ⟨i,hi,(congrArg token e).trans h⟩,
    fun ⟨i,hi,h⟩ => ⟨_,⟨i,hi,rfl⟩,h⟩⟩
lemma see_insert {z : MkB d J} {G} :
    See (insert z G) p ↔ token z = p ∨ See G p := by
  simp only [See,Finset.mem_insert,or_and_right,exists_or,exists_eq_left]
lemma see_singleton {z : MkB d J} : See {z} p ↔ token z = p := by simp [See]
lemma see_empty : ¬ See ∅ p := by simp [See]
lemma see_ed {c : RC d J} {n h} : token (MkB.ed c n h) = (c,.ed) := rfl
lemma see_un {x : Pl d} {u : {v : ℝ // 0 < v ∧ v < J}} {l r s} :
    token (.un x u l r s) = ((cellR (x,u.1) : RC d J),.un u.1 l r s) := rfl

lemma some_spoke {P : Prop} {L : ℕ} :
    (∃ i ∈ Finset.range (max 1 L), P) ↔ P :=
  ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨0,Finset.mem_range.2 (by omega),h⟩⟩

lemma see_vertex {X : Finset (Sl d)} {x : Pl d} {j : ℤ} {u : {u : ℝ // 0 < u ∧ u < J}}
    {l r : Letter} {s : ℤ} {k L n : ℕ} {P : Prop} [Decidable P] :
    See (vertex X x j u l r s k L n P) p ↔ V X x j u.1 l r s p := by
  unfold vertex V
  split <;>
    simp only [see_union,see_bi,see_insert,see_singleton,see_image,see_ed,see_un,stamp,
      some_spoke,see_empty,Finset.mem_filter,Finset.mem_univ,true_and]
  · constructor
    · rintro (((((h|h)|h)|⟨m,hm,h⟩))|h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.imp_right Or.inl))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    · tauto
  · tauto
end Tags

#print axioms Tags.see_vertex
end FH.CT
