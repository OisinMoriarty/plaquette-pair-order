/-
Every projectable lift away from free pins admits a clean representative, with agreement on all requested cells.
-/
import FH.CY_PSelect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

variable {B : Finset Site}

theorem Projectable.listing (h : Projectable X H B) :
    ∃ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), StrictMono ts ∧
      (∀ i, (ev i).ok B) ∧ pointList X H.acts = b0 ts ev := by
  let l := pointList X H.acts
  have m : ∀ i : Fin l.length, ∃ e : FreeEvent, e.ok B ∧
      l.get i = ⟨(l.get i).t,e.units,e.isPin⟩ := by
    intro i
    have v := List.mem_filter.mp (show l.get i ∈ pointList X H.acts from List.get_mem ..)
    exact h.full _ v.1 (of_decide_eq_true v.2)
  choose e q t using m
  refine ⟨l.length,fun i => (l.get i).t,e,fun i j ij =>
    List.pairwise_iff_get.mp h.sorted i j ij,q,?_⟩
  exact (List.ofFn_get l).symm.trans (congrArg List.ofFn (funext t))

theorem Projectable.clean (h : Projectable X H B) (f : ¬FH.PA.pinIn X H) :
    ∃ K : History, AgreeOn X H K ∧ Clean X K [] := by
  obtain ⟨g,s⟩ := space_exists H.acts
  obtain ⟨n,ts,ev,t,q,e⟩ := h.listing
  let pres := farList X g H.acts
  have r := point_perm X g H.acts
  rw [e] at r
  obtain ⟨k,a⟩ := s.agree h.order h.nice r
  refine ⟨_,a,fun b => f ((FH.R6.pin_agr a).mpr b),pres,n,ts,ev,rfl,k,⟨B,q⟩,t,?_,?_⟩
  · intro i a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hb,np⟩ := List.mem_filter.mp hb
    have m : (⟨ts i,(ev i).units,(ev i).isPin⟩ : Timed) ∈ pointList X H.acts := by
      rw [e]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have k := s.away hb (List.mem_filter.mp m).1
    simpa [lag,show ¬Pointed X b by simpa using np] using k.symm
  intro a ha u hu m
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have np : ¬ Pointed X b := by simpa using (List.mem_filter.mp hb).2
  exact (np ⟨u,hu,_,m⟩).elim

#print axioms Projectable.clean
end FH.CY
