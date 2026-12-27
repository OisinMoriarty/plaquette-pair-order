/-
Split a prescribed crossing move into its two one-site requests. One is exactly the core's recorded half, the other is served by the exterior.
-/
import FH.RS16_Frame
import FH.BP_Halves
import FH.HX_WT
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

def faceU (Q : Box) (inside : Bool) : FreeEvent → Unit1
  | .move x hr a b a' b' =>
    if decide (x ∈ Q.sites) = inside then ⟨x,a,a'⟩ else ⟨nbr x hr,b,b'⟩
  | .pin x a a' => ⟨x,a,a'⟩

def demands (Q : Box) (inside : Bool) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  List.ofFn fun i => (ts i,faceU Q inside (ev i))

structure Cross (Q : Box) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : Prop where
  clock : ts ∈ simplex Q n
  legal : ∀ i, FHGR.CrossEv Q (ev i)

theorem endpoints (m : FHGR.CrossEv Q e) :
    (faceU Q true e).x ∈ Q.sites ∧ (faceU Q false e).x ∉ Q.sites ∧
    adj (faceU Q true e).x (faceU Q false e).x := by
  cases e with
  | pin => contradiction
  | move x hr _ _ _ _ =>
    obtain ⟨_,h⟩ := m
    have a : adj x (nbr x hr) := by cases hr <;> simp [adj,nbr]
    by_cases s : x ∈ Q.sites
    · have t : nbr x hr ∉ Q.sites := fun z => h (iff_of_true s z)
      simpa [faceU,s,t] using a
    have t : nbr x hr ∈ Q.sites := by by_contra z;exact h (iff_of_false s z)
    simpa [faceU,s,t] using adj_comm a

theorem Cross.spare (f : Frame Q d) (m : Cross Q ts ev) :
    Ready (outside Q d) (demands Q false ts ev) := by
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  obtain ⟨hi,ho,a⟩ := endpoints (m.legal i)
  exact f.spare hi ho a

theorem events_ok (f : Frame Q d) (m : FHGR.CrossEv Q e) : e.ok (grid d) := by
  obtain ⟨hi,ho,a⟩ := endpoints m
  have t := (Finset.mem_sdiff.mp (f.spare hi ho a).1).1
  have i := f.sub hi
  cases e with
  | pin => contradiction
  | move x hr p q p' q' =>
    obtain ⟨h,_⟩ := m
    by_cases s : x ∈ Q.sites <;> simp [faceU,s] at t i
    · exact ⟨i,t,h⟩
    exact ⟨t,i,h⟩

theorem core_atom (m : FHGR.CrossEv Q e) (h : Q.t0 < t ∧ t < Q.t1) :
    (BP.oneHalf Q t e).map (fun a : Action => (a.t,a.u)) = [(t,faceU Q true e)] := by
  cases e with
  | pin => contradiction
  | move x hr _ _ _ _ =>
    obtain ⟨_,k⟩ := m
    by_cases s : x ∈ Q.sites
    · have r : nbr x hr ∉ Q.sites := fun z => k (iff_of_true s z)
      simp [BP.oneHalf,h,s,r,faceU]
    have r : nbr x hr ∈ Q.sites := by by_contra z;exact k (iff_of_false s z)
    simp [BP.oneHalf,h,s,r,faceU]

theorem Cross.wall (m : Cross Q ts ev) :
    (FHG.halves Q ⟨n,ts,ev⟩).map (fun a => (a.t,a.u)) = demands Q true ts ev := by
  rw [FHG.halves,List.map_flatMap]
  change (List.finRange n).flatMap (fun i => (BP.oneHalf Q (ts i) (ev i)).map
      fun a : Action => (a.t,a.u)) = _
  simp only [fun i => core_atom (m.legal i) (m.clock.2 i)]
  rw [demands,List.ofFn_eq_map,List.map_eq_flatMap]

theorem Cross.wall_clock (m : Cross Q ts ev) :
    (FHG.halves Q ⟨n,ts,ev⟩).map (·.t) = List.ofFn ts := by
  simpa [demands,Function.comp_def] using congrArg (List.map Prod.fst) m.wall

theorem Cross.timed (m : Cross Q ts ev) (w v : Word) :
    (⟨w,v,FHG.halves Q ⟨n,ts,ev⟩⟩ : Record).timed = (demands Q true ts ev).map tm := by
  rw [←m.wall,List.map_map];rfl
#print axioms Cross.timed
end FH.RS16
