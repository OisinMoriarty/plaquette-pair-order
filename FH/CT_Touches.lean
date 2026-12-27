import FH.CT_Cancel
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


def At (a : Ac d) (x : Pl d) : Prop := ∃ u ∈ uo a, u.1 = x

lemma at_iff {a : Ac d} {x : Pl d} : At a x ↔ (tu a x).isSome = true := by
  refine ⟨?_,tu_uo⟩
  rintro ⟨u,m,rfl⟩
  unfold tu
  rw [Option.isSome_map]
  by_contra p
  rw [Option.isSome_iff_ne_none,not_not,List.find?_eq_none] at p
  exact p u m (by simp)

lemma At.site {a : Ac d} {x : Pl d} (h : At a x) (g : A.Safe a) : x ∈ A.s.sites := by
  obtain ⟨u,m,rfl⟩ := h
  exact g _ m

lemma Safe.touched (B : Tile e K L) {a : Ac d} (h : A.Safe a) {x : Pl d} (u : At a x) :
    At (A.act B a) (A.s.xy B.s x) := by
  obtain ⟨y,m,rfl⟩ := u
  exact ⟨_,by rw [h.units B]; exact List.mem_map_of_mem m,rfl⟩

lemma Safe.at_src (B : Tile e K L) {a : Ac d} (h : A.Safe a) {x : Pl e}
    (u : At (A.act B a) x) : At a (B.s.xy A.s x) := by
  have q := (h.fwd B).touched A u
  rwa [h.act_back] at q

lemma find_eq {α : Type} {p q : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.find?_cons,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma Safe.tu_map (B : Tile e K L) {a : Ac d} (h : A.Safe a) {x : Pl d}
    (hx : x ∈ A.s.sites) : tu (A.act B a) (A.s.xy B.s x) = tu a x := by
  unfold tu
  rw [h.units B,List.find?_map,Option.map_map]
  apply congrArg (Option.map Prod.snd)
  apply find_eq
  intro y hy
  simp only [Function.comp_apply,single,decide_eq_decide]
  exact ⟨fun e => (A.s.spatial B.s).inj (h y hy) hx e,fun e => e ▸ rfl⟩

end Tile
#print axioms Tile.Safe.tu_map
end FH.CT
