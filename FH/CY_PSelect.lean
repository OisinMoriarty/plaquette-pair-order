/-
Represent actions touching the spatial projection as ordinary events. Their clocks form a strict subsequence.
-/
import FH.CY_PAgree
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

def pointList (X : Finset Cell) (l : List Timed) :=
  l.filter fun a => decide (Pointed X a)

def farList (X : Finset Cell) (g : ℝ) (l : List Timed) :=
  (l.filter fun a => !(decide (Pointed X a))).map (lag X g)

theorem point_perm (X : Finset Cell) (g : ℝ) (l : List Timed) :
    (farList X g l ++ pointList X l).Perm (l.map (lag X g)) := by
  have k := (List.filter_append_perm (fun a => decide (Pointed X a)) l).map (lag X g)
  rw [List.map_append] at k
  have e : (pointList X l).map (lag X g) = pointList X l := by
    apply List.map_congr_left (g:=id) _ |>.trans (List.map_id _)
    intro a ha
    simp [lag,show Pointed X a from of_decide_eq_true (List.mem_filter.mp ha).2]
  exact List.perm_append_comm.trans (by rw [←e];exact k)

structure Projectable (X : Finset Cell) (H : History) (B : Finset Site) : Prop where
  nice : Nice H
  order : H.acts.Pairwise fun a b => a.t ≤ b.t
  full : ∀ a ∈ H.acts, Pointed X a → ∃ e : FreeEvent, e.ok B ∧ a = ⟨a.t,e.units,e.isPin⟩
  sep : ∀ a ∈ H.acts, Pointed X a → ∀ b ∈ H.acts, Pointed X b → a.t = b.t → a = b

variable {B : Finset Site}

theorem Projectable.sorted (h : Projectable X H B) :
    (pointList X H.acts).Pairwise fun a b => a.t < b.t := by
  let l := pointList X H.acts
  have m : ∀ i, l.get i ∈ H.acts ∧ Pointed X (l.get i) := by
    intro i
    have v := List.mem_filter.mp (show l.get i ∈ pointList X H.acts from List.get_mem ..)
    exact ⟨v.1,of_decide_eq_true v.2⟩
  apply List.pairwise_iff_get.mpr
  intro i j ij
  have e := List.pairwise_iff_get.mp (h.order.filter (fun a => decide (Pointed X a))) i j ij
  apply lt_of_le_of_ne e
  intro eq
  have k := h.sep _ (m i).1 (m i).2 _ (m j).1 (m j).2 eq
  obtain ⟨u,hu,_⟩ := (m i).2
  exact List.pairwise_iff_get.mp ((h.nice.dst u.x).filter (fun a => decide (Pointed X a)))
    i j ij ⟨u,hu,rfl⟩ ⟨u,by rw [k] at hu;exact hu,rfl⟩ eq

#print axioms Projectable.sorted
end FH.CY
