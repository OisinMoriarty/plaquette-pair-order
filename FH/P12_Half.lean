/- The ordinary wall letter has exactly the signed count transfer of its free move. -/
import FH.P12_Switch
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
variable {hor : Bool} {l k l' k' : Letter} {z₀ : FreeEvent} {I : Finset Site}
open Classical

theorem half_expand (hw : Fits W V T) (x : Site) (hor : Bool) (t : ℝ)
    (l k l' k' : Letter) :
    halfScore V T t (.move x hor l k l' k') =
    if ((V.t0 < t ∧ t < V.t1) ∧ (x ∈ V.sites ∧ nbr x hor ∉ V.sites) ∧ plus hor = T.f ∧
      hit W V (st x t)) then l.n-l'.n
    else if ((V.t0 < t ∧ t < V.t1) ∧ (x ∉ V.sites ∧ nbr x hor ∈ V.sites) ∧ minus hor = T.f ∧
      hit W V (st (nbr x hor) t)) then k.n-k'.n else 0 := by
  by_cases ht : V.t0 < t ∧ t < V.t1
  · by_cases hx : x ∈ V.sites <;> by_cases hy : nbr x hor ∈ V.sites <;>
      simp [halfScore,halfList,ht,hx,hy,score_eq hw,Unit1.dn,plus,minus,ite_and]
  · simp [halfScore,halfList,ht]

theorem half_event (hw : Fits W V T) (hv : Wide V) (ht : t ≠ V.t0) (ho : z₀.ok I) :
    (halfScore V T t z₀:ℝ) = sgn T.f * W.move V (t,z₀) := by
  cases z₀ with
  | pin => simp [halfScore,halfList,Avg.Patch.move]
  | move x hor l k l' k' =>
    have hn := (ordMove_conserves l k l' k' ho.2.2).1
    simp only [move_eq,half_expand hw,through_hi hw hv ht,through_lo hw hv ht]
    by_cases h : crossing W V x hor t
    · rcases direction_cases hw h.1 with he | he
      · simp [he,h,(signed hor).1]
      · have e : minus hor ≠ plus hor := by cases hor <;> decide
        rw [show k.n-k'.n = -(l.n-l'.n) by omega]
        simp [he,h,e,(signed hor).2]
    · simp [h]

#print axioms half_event
end FH.QG.SH.MF.Tr.R12
