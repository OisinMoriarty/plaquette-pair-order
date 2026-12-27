import FH.CT_Adjacent
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


lemma Focus.safe {x : Pl d} (h : A.Focus x) {a : Ac d} (v : gd a) (u : At a x) :
    A.Safe a := by
  obtain ⟨w,hw,rfl⟩ := u
  intro y hy
  rcases a with ⟨z,hz⟩|p
  · have ok := evo_mem.1 hz
    cases z with
    | pin z m p =>
      simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_singleton] at hw hy
      subst w y
      exact h.site
    | move z b m n p q =>
      simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_cons,
        List.not_mem_nil,or_false] at hw hy
      have g := close_pair (A:=A) ok.1 b
        (by rcases hw with rfl|rfl; exact .inl h; exact .inr h)
      rcases hy with rfl|rfl
      · exact g.1
      · exact g.2
  · obtain ⟨z,l,r,s,rfl⟩ := v
    simp only [uo,List.mem_singleton] at hw hy
    subst w y
    exact h.site

lemma mem_acs {η : Hs d} {a : ℝ × Ac d} :
    a ∈ acs η ↔ ∃ i, (η.2 i,η.1.2.2 i) = a := List.mem_ofFn

lemma at_acs {η : Hs d} {t : ℝ} {a : Ac d} :
    (t,a) ∈ acs η ↔ ∃ i, η.2 i = t ∧ η.1.2.2 i = a := by
  simp only [mem_acs,Prod.mk.injEq]

lemma good {η : Hs d} (h : Can J η) {a : ℝ × Ac d} (u : a ∈ acs η) :
    0 < a.1 ∧ a.1 < J ∧ gd a.2 := by
  obtain ⟨i,rfl⟩ := mem_acs.1 u
  exact ⟨(h.tm i).1,(h.tm i).2,h.gd i⟩

end Tile
#print axioms Tile.Focus.safe
end FH.CT
