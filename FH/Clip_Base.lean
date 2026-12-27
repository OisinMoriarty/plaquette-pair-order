/-
Clip an arbitrary ordinary history at a cube. Only units at the sites of
the cube and in its time interval are removed. The initial word, action
times and all remaining unit labels are untouched.
-/
import FH.Sync_Access
import FH.HX_WT
open FH.R4 FH.HX.Cu FH.HX.Sh
noncomputable section
namespace FH.RiskH.Clip
open Classical
variable {Q : Box} {lam : Record} {h : History} {l : List Timed}
  {x : Site} {t : ℝ} {a : Timed}

def hit (Q : Box) (x : Site) (t : ℝ) : Prop :=
  x ∈ Q.sites ∧ Q.t0 < t ∧ t ≤ Q.t1

def strip (Q : Box) (a : Timed) : Timed :=
  ⟨a.t,a.us.filter fun u => decide (¬ hit Q u.x a.t),a.pin⟩

def outer (Q : Box) (h : History) : History := ⟨h.w,h.acts.map (strip Q)⟩

def InBox (Q : Box) (l : List Timed) :=
  ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites

structure Fit (Q : Box) (lam : Record) (h : History) : Prop where
  sorted : So' Timed.t h.acts
  legal : ∃ w, run h.acts h.w = some w
  lo : ∀ x ∈ Q.sites, wordAt h.w h.acts Q.t0 x = lam.wlo x
  hi : ∀ x ∈ Q.sites, wordAt h.w h.acts Q.t1 x = lam.whi x

theorem mem {u : Unit1} : u ∈ (strip Q a).us ↔ u ∈ a.us ∧ ¬ hit Q u.x a.t := by
  simp [strip]

theorem lone (Q : Box) (x : Site) (a : Timed) :
    alx x [strip Q a] = (alx x [a]).filter (fun p => decide (¬ hit Q x p.1)) := by
  by_cases e : hit Q x a.t
  · rw [al_none]
    · by_cases h : ∃ u ∈ a.us, u.x = x <;> simp [alx,h,e]
    · intro u hu eq
      exact (mem.mp hu).2 (eq.symm ▸ e)
  have eq : ((strip Q a).us.filter fun u => decide (u.x = x)) =
      (a.us.filter fun u => decide (u.x = x)) := by
    unfold strip
    dsimp only
    rw [List.filter_filter]
    refine List.filter_congr fun u _ => ?_
    by_cases h : u.x = x
    · simp [h,e]
    · simp [h]
  have vis : (∃ u ∈ (strip Q a).us, u.x = x) ↔ (∃ u ∈ a.us, u.x = x) := by
    constructor
    · rintro ⟨u,hu,hx⟩
      exact ⟨u,(mem.mp hu).1,hx⟩
    · rintro ⟨u,hu,hx⟩
      exact ⟨u,mem.mpr ⟨hu,hx.symm ▸ e⟩,hx⟩
  by_cases h : ∃ u ∈ a.us, u.x = x
  · simp [alx,vis,h,eq,e]
    exact ⟨rfl,rfl⟩
  · simp [alx,vis,h]

theorem list (Q : Box) (x : Site) (l : List Timed) :
    alx x (l.map (strip Q)) = (alx x l).filter (fun p => decide (¬ hit Q x p.1)) := by
  induction l with
  | nil => simp [alx]
  | cons a l ih =>
    rw [show a :: l = [a] ++ l by rfl,List.map_append,List.map_singleton,alx_append,alx_append,
      lone,ih,List.filter_append]

theorem low (Q : Box) (h : History) (x : Site) :
    wordAt (outer Q h).w (outer Q h).acts Q.t0 x = wordAt h.w h.acts Q.t0 x := by
  suffices eq : (h.acts.map (strip Q)).filter (fun a => decide (a.t ≤ Q.t0)) =
      h.acts.filter (fun a => decide (a.t ≤ Q.t0)) by
    simp only [outer,wordAt,eq]
  rw [List.filter_map]
  change (h.acts.filter fun a => decide (a.t ≤ Q.t0)).map (strip Q) = _
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro a ha
  have hl := of_decide_eq_true (List.mem_filter.mp ha).2
  have f : (a.us.filter fun u => decide (¬ hit Q u.x a.t)) = a.us :=
    List.filter_eq_self.mpr fun u _ => decide_eq_true fun h => h.2.1.not_ge hl
  unfold strip
  rw [f]
  rfl

theorem fits (u : Fit Q lam h) : ExtFits Q lam (outer Q h) := by
  refine ⟨?_,fun x hx => (low Q h x).trans (u.lo x hx)⟩
  intro a ha v hv hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
  exact (mem.mp hv).2 ⟨hz.1,hz.2.1,hz.2.2.le⟩

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.fits
