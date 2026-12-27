/-
FH.Qt17_Shift. Average only the normal crossing indicator. Free pins are removed before any gap estimate.
-/
import FH.Qt17_Clock
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}
variable {f : ℝ → ℝ} {A : Set ℝ}

def cut (fl : FreeList) (f : ℝ → ℝ) (i : Fin fl.1) : ℝ :=
  if (fl.2.2 i).isPin then 0 else f (fl.2.1 i)

theorem cut_sum (fl : FreeList) (f : ℝ → ℝ) :
    ∑ i, cut fl f i = ((moveTimes fl).map f).sum := by
  rw [← List.sum_ofFn,List.ofFn_eq_map,moveTimes,List.map_map]
  induction List.finRange fl.1 with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases a : (fl.2.2 i).isPin <;> simp [a,cut]

theorem marked_sum (R : Box) (fl : FreeList) (f : ℝ → ℝ) :
    marked R fl f = ((marks R fl).map (cut fl f)).sum := by
  rw [marked,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have g := (mem_marks.mp hi).2
  cases e : fl.2.2 i <;> simp [e,walk,FreeEvent.isPin,cut] at *

theorem weight_eq (R : Box) (fl : FreeList) (f : ℝ → ℝ) :
    ((marks R fl).map (cut fl f)).sum =
      ∑ i, cut fl f i * bad (¬ hit R (fl.2.1 i) (fl.2.2 i)) := by
  let X := fun i => hit R (fl.2.1 i) (fl.2.2 i)
  have a : ∀ l : List (Fin fl.1),
      ((l.filter fun i => decide (X i)).map (cut fl f)).sum =
      (l.map fun i => cut fl f i * bad (¬ X i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases k : X i
      · rw [List.filter_cons_of_pos (by simpa using k),List.map_cons,List.sum_cons,ih,
          List.map_cons,List.sum_cons]
        simp [bad,k]
      · rw [List.filter_cons_of_neg (by simpa using k),ih,List.map_cons,List.sum_cons]
        simp [bad,k]
  unfold marks
  rw [a,← List.ofFn_eq_map,List.sum_ofFn]


theorem marked_nn (pos : ∀ t, 0 ≤ f t) (R : Box) (fl : FreeList) :
    0 ≤ marked R fl f := by
  apply List.sum_nonneg
  intro t h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact pos _

theorem marked_bound (hu : 0 < u) (ph : Phase) (z : V3)
    (cost : Prices p A (moveTimes fl) f) :
    Bound u (total p A (moveTimes fl)*(24576/u)) (fun v => marked (cand ph z u v) fl f) := by
  have b := sum_bound Finset.univ
    (price:=fun i => cut fl f i*(24576/u))
    (cost:=fun i v => cut fl f i * bad (¬ hit (cand ph z u v) (fl.2.1 i) (fl.2.2 i)))
    (fun i _ => Bound.smul (miss_event hu ph z (fl.2.1 i) (fl.2.2 i))
      (by unfold cut;split;exact le_rfl;exact cost.pos _))
  rw [← Finset.sum_mul,cut_sum,cost.sum] at b
  refine b.mono fun v _ => ?_
  rw [marked_sum,weight_eq]

#print axioms marked_bound
end FH.Qt17
