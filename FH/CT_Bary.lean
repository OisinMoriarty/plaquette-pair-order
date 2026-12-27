import FH.CT_Average
import FH.CT_Balls
import FH.CT_Fiber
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

open Axis

def mean (X : Finset (RC d J)) : Point :=
  (avg X fun x => (pos x).1, avg X fun x => (pos x).2.1, avg X fun x => (pos x).2.2)

variable {X : Finset (RC d J)}

lemma bary_eq (h : X ⊆ A.W) (u : X.Nonempty) : baryC X = mean X := by
  rw [baryC,dif_pos u]
  have m := inside (h u.choose_spec)
  exact Prod.ext (center u (f:=fun x => (pos x).1) (fun _ hx => (inside (h hx)).1) m.1)
    (Prod.ext (center u (f:=fun x => (pos x).2.1) (fun _ hx => (inside (h hx)).2.1) m.2.1)
              (center u (f:=fun x => (pos x).2.2) (fun _ hx => (inside (h hx)).2.2) m.2.2))

lemma bary_inside (h : X ⊆ A.W) (u : X.Nonempty) : A.Inside (baryC X) := by
  rw [bary_eq h u]
  exact ⟨band_avg (f:=fun x => (pos x).1) u (fun _ hx => (inside (h hx)).1),
    band_avg (f:=fun x => (pos x).2.1) u (fun _ hx => (inside (h hx)).2.1),
    band_avg (f:=fun x => (pos x).2.2) u (fun _ hx => (inside (h hx)).2.2)⟩

lemma bary_map (B : Tile e K L) (h : X ⊆ A.W) (u : X.Nonempty) :
    baryC (X.image (A.gate B).phi) = A.trans B (baryC X) := by
  rw [bary_eq (img_sub B h) (u.image _),bary_eq h u]
  have l := (inj A B).mono h
  have v : ∀ x ∈ X, pos ((A.gate B).phi x) = A.trans B (pos x) :=
    fun _ hx => pos_map B (mem.1 (h hx)).wide
  unfold trans mean
  dsimp only
  refine Prod.ext (avg_shift u l ?_) (Prod.ext (avg_shift u l ?_) (avg_shift u l ?_))
    <;> intro x hx <;> rw [v x hx] <;> rfl

end Tile
#print axioms Tile.bary_map
end FH.CT
