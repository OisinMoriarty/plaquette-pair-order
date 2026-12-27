/-
D.17″. The shell cells as a family with the core counted as a single box.
-/
import FH.C8_Graph
import FH.SH_Leaf
noncomputable section
namespace FH.C8
open FH FH.QF FH.KG Finset
variable {n m : ℕ} {Q : Box} {y : Site × ℝ}

abbrev Index (n : ℕ) := Fin (skin n).card
def ix (n : ℕ) (i : Index n) : N3 := ((skin n).equivFin.symm i).val
theorem ix_mem (n : ℕ) (i : Index n) : ix n i ∈ skin n := ((skin n).equivFin.symm i).property
theorem ix_inj (n : ℕ) : Function.Injective (ix n) :=
  fun _ _ h => (skin n).equivFin.symm.injective (Subtype.ext h)
theorem ix_onto {u : N3} (hu : u ∈ skin n) : ∃ i, ix n i = u :=
  ⟨(skin n).equivFin ⟨u, hu⟩, by simp [ix]⟩

def start (n : ℕ) (o : Option (Index n)) : N3 := o.elim (fun _ => 2) (ix n)
def stop (n : ℕ) (o : Option (Index n)) : N3 :=
  o.elim (fun _ => n - 2) (fun i d => ix n i d + 1)

theorem fam (hn : 5 ≤ n) : Fam univ n (start n) (stop n) := by
  constructor
  · intro o _ d
    cases o with
    | none => simp [start, stop]; omega
    | some i => exact ⟨Nat.lt_succ_self _, (mem_skin.1 (ix_mem n i)).1 d⟩
  intro u hu
  have eq : ∀ i, (∀ d, start n (some i) d ≤ u d ∧ u d < stop n (some i) d) ↔ ix n i = u := by
    intro i
    change (∀ d, ix n i d ≤ u d ∧ u d < ix n i d + 1) ↔ _
    exact ⟨fun h => funext fun d => by have := h d; omega, fun h d => by rw [h]; omega⟩
  by_cases hi : u ∈ inner n
  · refine ⟨none, ⟨mem_univ _, mem_inner.1 hi⟩, ?_⟩
    rintro (_|i) ⟨-, h⟩
    · rfl
    · exact False.elim ((mem_sdiff.1 (ix_mem n i)).2 ((eq i).1 h ▸ hi))
  · obtain ⟨i, rfl⟩ := ix_onto (n := n) (u := u) (mem_sdiff.2 ⟨hu, hi⟩)
    refine ⟨some i, ⟨mem_univ _, (eq i).2 rfl⟩, ?_⟩
    rintro (_|j) ⟨-, h⟩
    · exact False.elim (hi (mem_inner.2 h))
    · exact congrArg some (ix_inj n ((eq j).1 h))

end FH.C8
#print axioms FH.C8.fam
