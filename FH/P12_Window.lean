/- Tangential membership leaves only the normal coordinate to determine membership of a bond end. -/
import FH.P12_Bond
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

def first (V : Box) (hor : Bool) := if hor then V.x1 else V.x2
def last (V : Box) (hor : Bool) := if hor then V.x1+V.L1 else V.x2+V.L2

theorem normal_plus (hw : Fits W V T) (he : T.f = plus hor) :
    planeN W V = last V hor := by
  have hd := direction_of_plus hw he
  have hn := at_plane hw (by rw [hd];cases hor <;> decide)
  rw [he] at hn
  cases hor <;> simp only [plus,last,Bool.false_eq_true,if_false,if_true,facePlane,sub_left_inj] at hn ⊢ <;>
    exact_mod_cast hn.symm

theorem normal_minus (hw : Fits W V T) (he : T.f = minus hor) :
    planeN W V = first V hor := by
  have hd := direction_of_minus hw he
  have hn := at_plane hw (by rw [hd];cases hor <;> decide)
  rw [he] at hn
  cases hor <;> simp [facePlane,minus,first] at hn ⊢ <;> exact hn.symm

theorem first_last (hv : Wide V) (hor : Bool) : first V hor < last V hor := by
  cases hor <;> simp [first,last] <;> first | have := hv.x;omega | have := hv.y;omega

theorem nbr_succ (he : W.dir = direction hor) :
    siteN W.dir (nbr x hor) = siteN W.dir x + 1 := by
  rw [he]
  cases hor <;> simp [siteN,nbr,direction]

theorem normal_site (hw : Fits W V T) (he : W.dir = direction hor) (hx : hit W V (st x t)) :
    x ∈ V.sites ↔ first V hor ≤ siteN W.dir x ∧ siteN W.dir x < last V hor := by
  rw [site_mem,he]
  cases hor
  · simp [hit,st,he,direction] at hx
    simp [siteN,first,last,direction,(hw.x_mem (x:=x) hx.1)]
  · simp [hit,st,he,direction] at hx
    simp [siteN,first,last,direction,(hw.y_mem (x:=x) hx.1)]

theorem normal_time (hw : Fits W V T) (he : W.dir = direction hor) (hx : hit W V (st x t))
    (ht : t ≠ V.t0) : V.t0 < t ∧ t < V.t1 := by
  have hr : rt W V t := by cases hor <;> simp [hit,st,he,direction] at hx <;> exact hx.2
  unfold rt at hr
  exact ⟨lt_of_le_of_ne (by linarith [hw.down]) ht.symm,by unfold Box.t1;linarith [hw.up]⟩

#print axioms normal_site
#print axioms normal_plus
#print axioms normal_minus
end FH.QG.SH.MF.Tr.R12
