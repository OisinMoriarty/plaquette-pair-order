/-
One cell per pin suffices. Coincidences only decrease the size of this cell set.
-/
import FH.C13_Wall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

variable {P : Params} {U : ℝ≥0∞} {f : Face} {t : ℝ}

def firstSite (L : List Unit1) : Site := match L with
  | [] => (0,0)
  | u :: _ => u.x

def mask (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : Finset Cell :=
  ((pres.filter Timed.pin).map fun a => (firstSite a.us,⌊a.t⌋)).toFinset ∪
  (Finset.univ.filter fun i => (ev i).isPin = true).image fun i => (firstSite (ev i).units,⌊ts i⌋)

theorem mask_size :
    (mask pres ts ev).card ≤ FHG.nPins ⟨n,ts,ev⟩ + (pres.filter Timed.pin).length := by
  unfold mask
  refine Finset.card_union_le _ _ |>.trans ?_
  rw [add_comm]
  exact Nat.add_le_add Finset.card_image_le ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))

def Single (pres : List Timed) := ∀ a ∈ pres, ∃ u, a.us = [u]

theorem pin_hit (p : Single pres) (h : FH.PA.pinIn X ⟨w,allActs pres ts ev⟩) :
    hits (mask pres ts ev) X := by
  obtain ⟨a,ha,hp,u,hu,⟨x,j⟩,hx,hx',ht⟩ := h
  change x = u.x at hx'
  have e : ⌊a.t⌋ = j := Int.floor_eq_iff.mpr ht
  subst x
  rw [←e] at hx
  refine ⟨(u.x,⌊a.t⌋),?_,hx⟩
  rcases List.mem_append.mp ((R4.chron_perm _).mem_iff.mp ha) with h|h
  · obtain ⟨u',q⟩ := p a h
    rw [q,List.mem_singleton] at hu
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨h,hp⟩,by rw [q,hu];rfl⟩))
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_univ i,hp⟩,?_⟩)
  change (ev i).isPin = true at hp
  change u ∈ (ev i).units at hu
  change (firstSite (ev i).units,⌊ts i⌋) = (u.x,⌊ts i⌋)
  cases m : ev i with
  | pin x b b' => simp [m,FreeEvent.units] at hu;rw [hu];rfl
  | move => simp [m,FreeEvent.isPin] at hp

#print axioms pin_hit
end FH.C13
