/-
FH.Qt17_Prices. One nonnegative function of move time simultaneously prices move–move and cap–move gaps. Its sum is exactly the quantity in (F12).
-/
import FH.Qt17_Successor
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}
variable {A : Set ℝ}

def total (p : ℝ) (A : Set ℝ) (L : List ℝ) :=
  ((gaps L).map (fee p)).sum + (L.map fun x => fee p (Metric.infDist x A)).sum

structure Prices (p : ℝ) (A : Set ℝ) (L : List ℝ) (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  away : ∀ x ∉ L, f x = 0
  sum : (L.map f).sum = total p A L
  free : ∀ x ∈ L, ∀ y ∈ L, x < y → fee p (y-x) ≤ f x
  caps : ∀ x ∈ L, ∀ y ∈ A, fee p |x-y| ≤ f x

theorem prices (hp : 0 < p) (s : L.Pairwise (· < ·))
    (a : A.Finite) (n : ∀ x ∈ L, x ∉ A) : ∃ f, Prices p A L f := by
  obtain ⟨g,pos,sum,free⟩ := assign hp s
  let f := fun x => if x ∈ L then g x + fee p (Metric.infDist x A) else 0
  have eq : ∀ x ∈ L, f x = g x + fee p (Metric.infDist x A) := fun _ m => if_pos m
  refine ⟨f,?_,fun _ u => if_neg u,?_,?_,?_⟩
  · intro x
    by_cases t : x ∈ L
    · rw [eq _ t];exact add_nonneg (pos _) (nn ..)
    exact le_of_eq (if_neg t).symm
  · rw [List.map_congr_left eq,List.sum_map_add,sum,total,FHGR.gaps_sorted s]
  · intro x hx y hy e
    rw [eq _ hx]
    exact (free x hx y hy e).trans (le_add_of_nonneg_right (nn ..))
  · intro x hx y hy
    have h := (a.isClosed.notMem_iff_infDist_pos ⟨y,hy⟩).mp (n x hx)
    have d := Metric.infDist_le_dist_of_mem (x:=x) hy
    rw [Real.dist_eq] at d
    rw [eq _ hx]
    exact (gap_cmp hp le_rfl h d).trans (le_add_of_nonneg_left (pos _))

#print axioms prices
end FH.Qt17
