/-
FH.Ins_Hist. All local observations, including after a fixed exterior is merged. The failure branch of a run is retained.
-/
import FH.Ins_Trace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Cu
variable {a b : List Timed} (p : ∀ x, alx x a = alx x b)
include p

theorem sorted_alx (x : Site) : alx x (chron a) = alx x (chron b) := by
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x) (alx_sorted (chron_so _) x) fun t => ?_
  rw [alx_chron,alx_chron]
  unfold FH.HX.Sh.fib
  rw [alx_filter x a (fun u => decide (u=t)),alx_filter x b (fun u => decide (u=t)),p]

theorem same_run (w : Word) : run a w = run b w := by
  apply Option.ext
  intro v
  simp only [run_ch,p]

theorem same_word (w : Word) (t : ℝ) : wordAt w a t = wordAt w b t := by
  unfold wordAt
  refine congrArg (fun l : Option Word => l.getD w) (same_run (fun x => sorted_alx (fun y => ?_) x) w)
  rw [alx_filter y a (fun u => decide (u ≤ t)),alx_filter y b (fun u => decide (u ≤ t)),p]

theorem same_occ (w : Word) (Q : Box) : occupation Q w a = occupation Q w b := by
  unfold occupation
  simp only [same_word p]

theorem agree (w : Word) (X : Finset Cell) : AgreeOn X ⟨w,a⟩ ⟨w,b⟩ := by
  intro z _
  refine ⟨fun t _ => congrFun (same_word p w t) z.1, ?_⟩
  have key (l : List Timed)
      (I : ∀ a : Timed, Decidable (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)) :
      ((l.filter fun a => @decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) (I a)).map
        fun a => (a.t, a.us.filter (fun u => decide (u.x = z.1)), a.pin)) =
      (alx z.1 l).filter fun q => @decide (q.1 ∈ cellTime z.2) (Classical.propDecidable _) := by
    unfold alx; rw [List.filter_map, List.filter_filter]
    congr 1; exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp
  dsimp only
  exact (key a _).trans ((congrArg _ (p z.1)).trans (key b _).symm)

theorem agree_ext (w : Word) (h : History) (X : Finset Cell) :
    AgreeOn X (merge h ⟨w,a⟩) (merge h ⟨w,b⟩) := by
  unfold merge
  apply agree
  apply sorted_alx
  intro x
  simp only [alx_append,p]

#print axioms agree_ext
#print axioms same_occ
end FH.Ins
