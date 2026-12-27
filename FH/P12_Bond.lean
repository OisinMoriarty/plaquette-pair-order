/- One oriented crossing predicate for free moves, shared by geometric and letter fluxes. -/
import FH.P12_Center
import FH.P12_Scores
import FH.Sanity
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

def direction (hor : Bool) : Fin 3 := if hor then 0 else 1
def plus (hor : Bool) := if hor then Face.x1hi else Face.x2hi
def minus (hor : Bool) := if hor then Face.x1lo else Face.x2lo

def crossing (W : Panel) (V : Box) (x : Site) (hor : Bool) (t : ℝ) : Prop :=
  W.dir = direction hor ∧ siteN W.dir (nbr x hor) = planeN W V ∧ hit W V (st (nbr x hor) t)

theorem move_eq (W : Panel) (V : Box) (x : Site) (hor : Bool) (t : ℝ)
    (l k l' k' : Letter) :
    W.move V (t,.move x hor l k l' k') =
    if crossing W V x hor t then ((l.n-l'.n:ℤ):ℝ) else 0 := by
  by_cases ho : W.dir = direction hor
  · cases hor <;>
      simp [Avg.Patch.move,crossing,hit,st,planeN,siteN,nbr,ho,direction,rt,rx_int,ry_int,
        and_comm,and_assoc,and_left_comm]
  · rw [if_neg (fun h => ho h.1)]
    cases hor <;> simp [Avg.Patch.move,direction] at ho ⊢ <;> simp [ho]

theorem direction_cases (hw : Fits W V T) (he : W.dir = direction hor) :
    T.f = plus hor ∨ T.f = minus hor := by
  rw [hw.dir] at he
  cases hor <;> cases hf : T.f <;> simp [hf,axisOf,plus,minus,direction] at he ⊢

theorem direction_of_plus (hw : Fits W V T) (he : T.f = plus hor) : W.dir = direction hor := by
  rw [hw.dir,he]
  cases hor <;> rfl

theorem direction_of_minus (hw : Fits W V T) (he : T.f = minus hor) : W.dir = direction hor := by
  rw [hw.dir,he]
  cases hor <;> rfl

theorem same_hit (he : W.dir = direction hor) :
    hit W V (st x t) ↔ hit W V (st (nbr x hor) t) := by
  cases hor <;> simp [hit,he,direction,st,nbr]

theorem signed (hor : Bool) : sgn (plus hor) = 1 ∧ sgn (minus hor) = -1 := by
  cases hor <;> norm_num [sgn,plus,minus,inw]

#print axioms move_eq
end FH.QG.SH.MF.Tr.R12
