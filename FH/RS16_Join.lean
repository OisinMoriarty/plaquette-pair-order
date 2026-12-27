/-
Run both projections simultaneously. The common final word has the requisite total parity and agrees off the square, so it can always be closed.
-/
import FH.RS16_View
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

def native (R : Finset Site) (π : List Timed) : Prop :=
  ∀ q ∈ π, (∀ z ∈ q.us, z.x ∈ R) ∧ FH.Fin.unitsPar q.us = 0

theorem own (e : ∀ i, (ev i).ok R) : native R (b0 ts ev) := by
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact ⟨(FH.Fin.free_units _ (e i)).2.2.1,(FH.Fin.free_units _ (e i)).2.1⟩

theorem FreeEvent_ok_more (h : R ⊆ S) (he : e.ok R) : e.ok S := by
  cases e with
  | pin => exact ⟨h he.1,he.2⟩
  | move => exact ⟨h he.1,h he.2.1,he.2.2⟩

theorem Cross.native (f : Frame Q d) (m : Cross Q ts ev)
    (cok : ∀ i, (ce i).ok Q.sites) (ook : ∀ i, (oe i).ok (outside Q d)) :
    RS16.native (grid d) (combined ts ev ct ce ot oe) := by
  intro q hq
  have hm := (FH.R4.chron_perm _).mem_iff.mp hq
  rcases List.mem_append.mp hm with h | h
  · rcases List.mem_append.mp h with u | u
    · exact own (fun i => events_ok f (m.legal i)) q u
    exact own (fun i => FreeEvent_ok_more f.sub (cok i)) q u
  exact own (fun i => FreeEvent_ok_more Finset.sdiff_subset (ook i)) q h

theorem native.restore (h : native R π) (hr : run π w = some v) :
    parity R v = parity R w ∧ ∀ z ∉ R, v z = w z := by
  have hh := fun q hq => (h q hq).1
  have a := (FH.Fin.run_count π w v hr hh).2
  have b : FH.Fin.listPar π = 0 := by
    rw [FH.Fin.listPar,List.sum_eq_zero]
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact (h q hq).2
  rw [b,add_zero] at a
  refine ⟨a,?_⟩
  intro z hz
  have i : alx z π = [] := by
    unfold alx
    rw [List.filter_eq_nil_iff.mpr,List.map_nil]
    intro q hq
    simp only [decide_eq_true_eq]
    rintro ⟨u,hu,ex⟩
    exact hz (ex ▸ hh q hq u hu)
  have p := (run_ch _ _ _).mp hr z
  rw [i] at p
  exact (Option.some.inj p.symm)

def mix (R : Finset Site) (v u : Word) : Word := fun x => if x ∈ R then v x else u x

theorem Cross.join (m : Cross Q ts ev)
    (cok : ∀ i, (ce i).ok Q.sites) (ook : ∀ i, (oe i).ok (outside Q d))
    (ir : run (allActs ((demands Q true ts ev).map tm) ct ce) w = some v)
    (or' : run (allActs ((demands Q false ts ev).map tm) ot oe) w = some u) :
    run (combined ts ev ct ce ot oe) w = some (mix Q.sites v u) := by
  rw [run_ch]
  intro x
  by_cases h : x ∈ Q.sites
  · rw [m.core ook h,mix,if_pos h]
    exact (run_ch _ _ _).mp ir x
  rw [m.outer cok h,mix,if_neg h]
  exact (run_ch _ _ _).mp or' x

#print axioms Cross.join
#print axioms native.restore
end FH.RS16
