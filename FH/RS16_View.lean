/-
The projected action list at each site agrees exactly with its one-sided schedule, including pin flags and same-time order.
-/
import FH.RS16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

theorem same_chron {L M : List Timed} (h : alx x L = alx x M) :
    alx x (chron L) = alx x (chron M) := by
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) _) (alx_sorted (chron_so _) _) ?_
  intro t
  rw [alx_chron,alx_chron]
  unfold FH.HX.Sh.fib
  rw [alx_filter _ _ (fun u => decide (u=t)),alx_filter _ _ (fun u => decide (u=t)),h]

theorem no_view (h : ∀ i, (ev i).ok R) (x : Site) (hx : x ∉ R) :
    alx x (b0 ts ev) = [] := by
  unfold alx
  rw [List.filter_eq_nil_iff.mpr, List.map_nil]
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  simp only [decide_eq_true_eq]
  rintro ⟨z,hz,ex⟩
  exact hx (ex ▸ (FH.Fin.free_units _ (h i)).2.2.1 z hz)

theorem flat_view (x : Site) (L : List Timed) :
    alx x L = L.flatMap (fun a => alx x [a]) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons,← ih,← alx_append];rfl

theorem split_view (m : FHGR.CrossEv Q e) (t : ℝ) (x : Site) :
    alx x [⟨t,e.units,e.isPin⟩] = alx x [tm (t,faceU Q (decide (x ∈ Q.sites)) e)] := by
  cases e with
  | pin => contradiction
  | move p hor a b a' b' =>
    obtain ⟨_,r⟩ := m
    have ne : nbr p hor ≠ p := by cases p;cases hor <;> simp [nbr]
    by_cases eq : p = x
    · subst x
      simp [alx,tm,faceU,FreeEvent.units,FreeEvent.isPin,ne]
    by_cases eq' : nbr p hor = x
    · subst x
      by_cases s : p ∈ Q.sites
      · have u : nbr p hor ∉ Q.sites := fun z => r (iff_of_true s z)
        simp [alx,tm,faceU,FreeEvent.units,FreeEvent.isPin,s,u,eq]
      have u : nbr p hor ∈ Q.sites := by by_contra z;exact r (iff_of_false s z)
      simp [alx,tm,faceU,FreeEvent.units,FreeEvent.isPin,s,u,eq]
    rw [faceU]
    split <;> simp [alx,tm,FreeEvent.units,eq,eq']

theorem Cross.view (h : Cross Q ts ev) (x : Site) :
    alx x (b0 ts ev) = alx x ((demands Q (decide (x ∈ Q.sites)) ts ev).map tm) := by
  rw [flat_view,flat_view x (List.map _ _),b0,demands,List.ofFn_eq_map,List.ofFn_eq_map,
    List.flatMap_map,List.map_map,List.flatMap_map]
  exact List.flatMap_congr (fun i _ => split_view (h.legal i) _ _)

def combined (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (ct : Fin m → ℝ) (ce : Fin m → FreeEvent)
    (ot : Fin l → ℝ) (oe : Fin l → FreeEvent) :=
  chron (b0 ts ev ++ b0 ct ce ++ b0 ot oe)

theorem Cross.core (h : Cross Q ts ev) (ok : ∀ i, (oe i).ok (outside Q d))
    (hx : x ∈ Q.sites) :
    alx x (combined ts ev ct ce ot oe) =
    alx x (allActs ((demands Q true ts ev).map tm) ct ce) := by
  refine same_chron ?_
  rw [alx_append,alx_append,alx_append,no_view ok x (fun e => (Finset.mem_sdiff.mp e).2 hx),
    h.view x,decide_eq_true hx,List.append_nil]
  rfl

theorem Cross.outer (h : Cross Q ts ev) (ok : ∀ i, (ce i).ok Q.sites)
    (hx : x ∉ Q.sites) :
    alx x (combined ts ev ct ce ot oe) =
    alx x (allActs ((demands Q false ts ev).map tm) ot oe) := by
  refine same_chron ?_
  rw [alx_append,alx_append,alx_append,no_view ok x hx,
    h.view x,decide_eq_false hx,List.append_nil]
  rfl

#print axioms Cross.core
#print axioms Cross.outer
end FH.RS16
