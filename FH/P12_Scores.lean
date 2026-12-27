/- Signed decomposition of a candidate's wall record, without any legality or exclusion assumption. -/
import FH.P12_Register
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

theorem scores (V : Box) (T : Tile) (l : Record) :
    (l.acts.map (score V T)).sum = -sumDn (onTile V l T) := by
  classical
  unfold onTile sumDn
  induction l.acts with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a.f=T.f ∧ a.foot ∈ T.region V
    · rw [List.map_cons,List.sum_cons,ih,List.filter_cons_of_pos (by simpa using ha),
        List.map_cons,List.sum_cons,score,if_pos ha]
      ring
    · rw [List.map_cons,List.sum_cons,ih,List.filter_cons_of_neg (by simpa using ha),
        score,if_neg ha,zero_add]

theorem cap_scores (V : Box) (T : Tile) (G : Graph) (rk : RankRule) :
    ((capsOf rk V G).map (score V T)).sum = ∑ e, cap rk V T G e := by
  classical
  rw [capsOf,List.map_map]
  have h (l : List (Fin G.E)) : ((l.filter fun e => decide (Crossing V G e)).map
      (score V T ∘ capOf rk V G)).sum = (l.map (cap rk V T G)).sum := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases he : Crossing V G e <;> simp [he,ih,cap]
  rw [h,←List.ofFn_eq_map,List.sum_ofFn]

open Classical in
def halfList (V : Box) (t : ℝ) (z : FreeEvent) : List Action :=
    match z with
    | .move x h a b a' b' =>
      if V.t0 < t ∧ t < V.t1 then
        if x ∈ V.sites ∧ nbr x h ∉ V.sites then
          let f := if h then Face.x1hi else Face.x2hi
          [⟨t, ⟨x, a, a'⟩, f, faceFoot f x t, .half⟩]
        else if x ∉ V.sites ∧ nbr x h ∈ V.sites then
          let f := if h then Face.x1lo else Face.x2lo
          [⟨t, ⟨nbr x h, b, b'⟩, f, faceFoot f (nbr x h) t, .half⟩]
        else []
      else []
    | .pin .. => []

def halfScore (V : Box) (T : Tile) (t : ℝ) (z : FreeEvent) : ℤ :=
  ((halfList V t z).map (score V T)).sum

theorem half_scores (V : Box) (T : Tile) (fl : FreeList) :
    ((halves V fl).map (score V T)).sum = ∑ i, halfScore V T (fl.2.1 i) (fl.2.2 i) := by
  let a (i : Fin fl.1) := halfList V (fl.2.1 i) (fl.2.2 i)
  have h (l : List (Fin fl.1)) : ((l.flatMap a).map (score V T)).sum =
      (l.map fun i => halfScore V T (fl.2.1 i) (fl.2.2 i)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons];rfl
  rw [show halves V fl = (List.finRange fl.1).flatMap a from rfl,h,←List.ofFn_eq_map,List.sum_ofFn]

#print axioms cap_scores
#print axioms half_scores
#print axioms scores
end FH.QG.SH.MF.Tr.R12
