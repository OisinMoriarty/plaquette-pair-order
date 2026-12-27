/-
The sorted torus labelling gives exactly the constructed cycle.
-/
import FH.RS16_Sorted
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

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

theorem joined_perm (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    (b0 bt be).Perm (combined ts ev ct ce ot oe ++ allActs [] st se) := by
  have p : (b0 bt be).Perm ((b0 ts ev ++ b0 ct ce ++ b0 ot oe) ++ b0 st se) := by
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add,add_assoc]
    have h := congrArg (Multiset.map FH.HX.Cu.tmE) j
    simp only [allEv,Multiset.map_add,ms_list,Multiset.map_coe,List.map_ofFn] at h
    exact h
  exact p.trans ((chron_perm _).append (chron_perm _)).symm

theorem Complete.early (c : Complete Q d ts ev ct ce ot oe st se w v)
    {q : Timed} (hq : q ∈ combined ts ev ct ce ot oe) : q.t < Q.t1 := by
  rcases List.mem_append.mp ((chron_perm _).mem_iff.mp hq) with hp|hp
  · rcases List.mem_append.mp hp with hy|hy
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact (c.clock.2 i).2
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact (c.time.2 i).2
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact (c.side.2 i).2

theorem Complete.late (c : Complete Q d ts ev ct ce ot oe st se w v)
    {q : Timed} (hq : q ∈ allActs [] st se) : Q.t1 < q.t := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ((chron_perm (b0 st se)).mem_iff.mp hq)
  exact (c.seam.2 i).1

theorem Complete.joined (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    b0 bt be = combined ts ev ct ce ot oe ++ allActs [] st se := by
  have hs : (b0 bt be).Pairwise fun a b => a.t < b.t := List.pairwise_ofFn.mpr fun _ _ h => mono h
  rw [← FH.R3.chron_eq (joined_perm j) hs]
  exact chron_id (List.pairwise_append.mpr ⟨chron_so _,chron_so _,fun _ h _ q =>
    (c.early h).le.trans (c.late q).le⟩)

#print axioms Complete.joined
end FH.RS16
