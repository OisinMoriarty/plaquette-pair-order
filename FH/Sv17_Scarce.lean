/-
FH.Sv17_Scarce. Separate the cap and crowded-move contribution. Its price will count every incidence only once per level.
-/
import FH.Sv17_Crowded
import FH.Cn17_Charge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

def inc (R : Box) (T : Tile) (a : Action) : Bool := decide (a.f = T.f ∧ a.foot ∈ T.region R)

def piece (R : Box) (fl : FreeList) (i : Fin fl.1) :=
  oneHalf R (fl.2.1 i) (fl.2.2 i)

def part (D : ℝ) (R : Box) (fl : FreeList) (i : Fin fl.1) :=
  if hot D fl i then piece R fl i else []

def scarce (D : ℝ) (rk : RankRule) (h : MHist) (R : Box) : Record :=
  ⟨h.word R.t0,h.word R.t1,
    (List.finRange h.fl.1).flatMap (part D R h.fl) ++ capsOf rk R h.G⟩

theorem supported (h : MHist) (ha : a ∈ (scarce D rk h R).acts) :
    a ∈ (candRec rk h R).acts := by
  simp only [scarce,candRec,halves_eq,List.mem_append,List.mem_flatMap] at ha ⊢
  rcases ha with ⟨i,m,p⟩|q
  · refine Or.inl ⟨i,m,?_⟩
    unfold part at p
    split at p
    · exact p
    simp at p
  exact Or.inr q

theorem ok_scarce (h : MHist) (wf : WellFormed R (candRec rk h R))
    (nil : (candRec rk h R).added = []) :
    WellFormed R (scarce D rk h R) ∧ (scarce D rk h R).added = [] := by
  exact ⟨fun a ha => wf a (supported h ha),List.filter_eq_nil_iff.mpr
    (fun a ha => (List.filter_eq_nil_iff.mp nil) a (supported h ha))⟩

theorem lengths {n : ℕ} (f : Fin n → List Action) (p : Action → Bool) :
    ((((List.finRange n).flatMap f).filter p).length : ℝ) =
      ∑ i, (((f i).filter p).length : ℝ) := by
  have e : ∀ l : List (Fin n), (((l.flatMap f).filter p).length : ℝ) =
      (l.map fun i => (((f i).filter p).length : ℝ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.filter_append,List.length_append,Nat.cast_add,
        List.map_cons,List.sum_cons,ih]
  rw [e,← List.ofFn_eq_map,List.sum_ofFn]

def cold (D : ℝ) (R : Box) (T : Tile) (fl : FreeList) (i : Fin fl.1) : ℝ :=
  if hot D fl i then 0 else ((piece R fl i).filter (inc R T)).length

theorem split_KP (D : ℝ) (R : Box) (T : Tile) (rk : RankRule) (h : MHist) :
    (KP R (candRec rk h R) T : ℝ) =
      (∑ i, cold D R T h.fl i) + (KP R (scarce D rk h R) T : ℝ) := by
  simp only [KP,onTile,candRec,scarce,halves_eq,List.filter_append,List.length_append,
    Nat.cast_add,lengths,← add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases g : hot D h.fl i
  · simp [cold,part,g,piece]
  simp [cold,part,g,piece,show inc R T = (fun a => decide (a.f = T.f ∧ a.foot ∈ T.region R)) from rfl]

theorem length_scarce (D : ℝ) (R : Box) (rk : RankRule) (h : MHist) :
    ((scarce D rk h R).acts.length : ℝ) =
    countX R h.G + ∑ i, extra D h.fl i * bad (¬ hit R (h.fl.2.1 i) (h.fl.2.2 i)) := by
  have k := lengths (part D R h.fl) (fun _ => true)
  simp only [List.filter_true] at k
  simp only [scarce,List.length_append,Nat.cast_add,k,W.capsOf_len]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg List.length (half_times R (h.fl.2.1 i) (h.fl.2.2 i))
  rw [List.length_map] at e
  by_cases t : hot D h.fl i <;> by_cases m : hit R (h.fl.2.1 i) (h.fl.2.2 i) <;>
    simp [part,piece,t,m,e,bad,extra]

#print axioms length_scarce
#print axioms split_KP
end FH.Sv17
