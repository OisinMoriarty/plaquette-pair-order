import FH.CT_Foot
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

lemma Frame.sums {A : Type} [AddCommMonoid A] (a : Frame S T)
    {f : S → A} {g : T → A} (hf : ∀ x ∉ a.X, f x = 0)
    (hg : ∀ y ∉ a.Y, g y = 0) (m : ∀ x ∈ a.X, g (a.u x) = f x) :
    ∑ y, g y = ∑ x, f x := by
  rw [← Finset.sum_subset (Finset.subset_univ a.X) (fun x _ hx => hf x hx),
      ← Finset.sum_subset (Finset.subset_univ a.Y) (fun y _ hy => hg y hy),a.sum]
  exact Finset.sum_congr rfl m

open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


def points (a : Gate d J e K) : Frame (Sl d) (Sl e) := a.xy.fr

lemma sort_lt {x y : Sl d} (hx : x ∈ a.xy.fr.X) (hy : y ∈ a.xy.fr.X) :
    a.points.u x < a.points.u y ↔ x < y :=
  (a.sorted x hx y hy).symm
lemma sort_le {x y : Sl d} (hx : x ∈ a.xy.fr.X) (hy : y ∈ a.xy.fr.X) :
    a.points.u x ≤ a.points.u y ↔ x ≤ y :=
  by rw [← not_lt,sort_lt hy hx,not_lt]

namespace Room
variable (h : Room a b ε hor ω)
include h

lemma enter (i : Fin ω.1.1) :
    sit b (FHG.tor e) (((a.move b ε hor ω).1.2.1 i).1.mat D ε hor)
      ((a.move b ε hor ω).1.2.1 i).2.2 ((a.move b ε hor ω).1.2.1 i).2.1 =
    sit b (FHG.tor d) ((ω.1.2.1 i).1.mat D ε hor)
      (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1 :=
  (a.xy.entry h.hd a.sorted (h.spot i).1 ε hor
    (Frame.push_states (a:=a.xy.fr) (fun x hx => (h.outer i x hx).1))
    (Frame.push_states (a:=a.xy.fr) (fun x hx => (h.outer i x hx).2))).symm

lemma spotSum {A : Type} [AddCommMonoid A] (i : Fin ω.1.1)
    {f : Sl d → A} {g : Sl e → A} (m : ∀ x ∈ (Y₁).X (ω.1.2.1 i).1, g (a.xy.fr.u x) = f x) :
    (∑ y ∈ (Y₂).X ((a.move b ε hor ω).1.2.1 i).1, g y) =
    ∑ x ∈ (Y₁).X (ω.1.2.1 i).1, f x := by
  rw [h.XA]
  have j : Set.InjOn a.xy.fr.u (↑((Y₁).X (ω.1.2.1 i).1) : Set (Sl d)) := a.xy.fr.inj.mono (h.spot i).1
  refine (Finset.sum_image (f:=fun y : (FHG.tor e).V => g y) (s:=((ω.1.2.1 i).1.X D)) j).trans ?_
  exact Finset.sum_congr rfl m

end Room
end Gate

#print axioms Gate.Room.enter
#print axioms Gate.Room.spotSum
end FH.CT
