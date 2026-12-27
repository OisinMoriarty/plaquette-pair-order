/-
Site-by-site order suffices to keep the run unchanged after reordering the inactive part of a clock tie.
-/
import FH.CY_PGaps
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

def Ordered (l : List Timed) (x : Site) :=
  l.Pairwise fun a b => (∃ u ∈ a.us, u.x = x) → (∃ u ∈ b.us, u.x = x) → a.t < b.t

theorem Ordered.srt (p : Ordered l x) (o : One l x) : Srt (TV l x) := by
  unfold Srt TV
  rw [List.pairwise_flatMap]
  refine ⟨fun a ha => ?_,?_⟩
  · have h : (UV x a).length ≤ 1 := by
      unfold UV; rw [List.length_map];exact o a ha
    match UV x a, h with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  refine List.Pairwise.imp (fun r q hq q' hq' => ?_) p
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq'
  exact r ⟨u,(List.mem_filter.mp hu).1,of_decide_eq_true (List.mem_filter.mp hu).2⟩
    ⟨v,(List.mem_filter.mp hv).1,of_decide_eq_true (List.mem_filter.mp hv).2⟩

theorem Space.ordered (p : Space l g) (so : l.Pairwise fun a b => a.t ≤ b.t)
    (e : Dst l x) (X : Finset Cell) : Ordered (l.map (lag X g)) x := by
  rw [Ordered,List.pairwise_map,List.pairwise_iff_get]
  intro i j hij a b
  have d := List.pairwise_iff_get.mp so i j hij
  have k := List.pairwise_iff_get.mp e i j hij a b
  exact p.lt (List.get_mem _ _) (List.get_mem _ _) (d.lt_of_ne k) X

theorem Ordered.sorted (p : Ordered l x) (o : One l x) (e : l'.Perm l) :
    One (chron l') x ∧ Dst (chron l') x ∧ TV (chron l') x = TV l x := by
  have v := (chron_perm l').trans e
  have b : One (chron l') x := fun a ha => o a (v.mem_iff.mp ha)
  have t : Dst (chron l') x :=
    v.symm.pairwise (show Dst l x from List.Pairwise.imp (fun h u z => (h u z).ne) p)
      (fun r h k => (r k h).symm)
  have s : Ordered (chron l') x := ((chron_le l').and t).imp fun ⟨a,c⟩ i j => a.lt_of_ne (c i j)
  refine ⟨b,t,(s.srt b).eq (p.srt o) ?_⟩
  intro q
  rw [mem_TV,mem_TV]
  exact exists_congr fun a => by rw [v.mem_iff]

#print axioms Ordered.sorted
end FH.CY
