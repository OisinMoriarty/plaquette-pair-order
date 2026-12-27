/-
The actual prefix reads a marker list only through its set of markers.
Vertex numbers of a recut graph can therefore be chosen freely.
-/
import FH.P84A_MarkWindow
import FH.P_Model
noncomputable section
namespace P84T
open FH Classical
open FH.P84A (MarksSame)
variable {Φ : FHG.MPot} {X : Finset Cell} {M N K : FHG.Marks}

structure Loose (Φ : FHG.MPot) : Prop where
  reads : ∀ X h h' m m', AgreeOn X h h' → MarksSame X m m' → Φ X h m = Φ X h' m'

theorem marks_refl (X : Finset Cell) (M : FHG.Marks) : MarksSame X M M := fun _ _ _ => Iff.rfl
theorem marks_symm (h : MarksSame X M N) : MarksSame X N M := fun x t m => (h x t m).symm
theorem marks_trans (h : MarksSame X M N) (k : MarksSame X N K) : MarksSame X M K :=
  fun x t m => (h x t m).trans (k x t m)
theorem marks_filter (h : M.filter (fun p => decide ((p.1,⌊p.2⌋) ∈ X)) =
    N.filter (fun p => decide ((p.1,⌊p.2⌋) ∈ X))) : MarksSame X M N := by
  intro x t m
  have a := congrArg (fun l => (x,t) ∈ l) h
  simpa [List.mem_filter,m] using a

section prefix_
open FH.HI FH.PA FH.R6
variable {D : Local} {b : SBas D} {cst : CstF} {F : FHG.Fix3} {q : FHG.Par} {μ m : ℝ}

theorem marks_image {d J : ℕ} [NeZero d] [NeZero J] (a : Site) (j : ℤ)
    (h : MarksSame X M N) :
    mrX d J (FH.shiftCells a j X) (mkS a j M) = mrX d J (FH.shiftCells a j X) (mkS a j N) := by
  have one : ∀ {M N : FHG.Marks}, MarksSame X M N →
      mrX d J (FH.shiftCells a j X) (mkS a j M) ⊆ mrX d J (FH.shiftCells a j X) (mkS a j N) := by
    intro M N h z hz
    unfold mrX at hz ⊢
    rw [List.mem_toFinset,List.mem_map] at hz ⊢
    obtain ⟨p,hp,e⟩ := hz
    obtain ⟨hp,k⟩ := List.mem_filter.mp hp
    refine ⟨p,List.mem_filter.mpr ⟨?_,k⟩,e⟩
    obtain ⟨⟨x,t⟩,hx,rfl⟩ := List.mem_map.mp hp
    have v : (x,⌊t⌋) ∈ X := by
      have r := of_decide_eq_true k
      dsimp only at r
      rw [Int.floor_add_intCast] at r
      exact mem_shift.mp r
    exact List.mem_map.mpr ⟨_,(h x t v).mp hx,rfl⟩
  exact Finset.Subset.antisymm (one h) (one (marks_symm h))

theorem prefix_loose (k : ℕ) (y : FHG.Fld) (g : ℝ) : Loose (prefB D b cst F q μ m k y g) := by
  refine ⟨fun X h h' M N a s => ?_⟩
  rw [prefB_reads (D:=D) (b:=b) (cst:=cst) (F:=F) (q:=q) (μ:=μ) (m:=m) k y g X h h' M M a rfl]
  unfold prefB prefTB
  rw [marks_image _ _ s]

theorem model_loose (k : ℕ) (y : FHG.Fld) (g : ℝ) :
    Loose ((FH.P.modelP D (prefB D b cst)).pref F q μ k y g) := prefix_loose k y g
end prefix_

#print axioms marks_filter
#print axioms marks_image
#print axioms prefix_loose
#print axioms model_loose
end P84T
