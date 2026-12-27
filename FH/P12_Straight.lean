/- Signed geometric flux of one free event. -/
import FH.P12_FreeGeo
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

theorem straight (hw : Fits W V T) (x : Site) (hor : Bool) (t : ℝ) :
    (segCross V T (st x t) (st (nbr x hor) t):ℝ) =
      if crossing W V x hor t then sgn T.f else 0 := by
  rw [seg,hw.geo]
  by_cases he : W.dir = direction hor
  · rw [along_hit he,Int.cast_ite,unit_jump hw he]
    simp [crossing,he]
    split_ifs <;> tauto
  · simp [crossing,he,jump_zero hw he]

theorem straight_back (hw : Fits W V T) (x : Site) (hor : Bool) (t : ℝ) :
    (segCross V T (st (nbr x hor) t) (st x t):ℝ) =
      if crossing W V x hor t then -sgn T.f else 0 := by
  have h : jump V T.f (st (nbr x hor) t) (st x t) = - jump V T.f (st x t) (st (nbr x hor) t) :=
    (neg_sub _ _).symm
  rw [seg,hw.geo,h]
  by_cases he : W.dir = direction hor
  · rw [along_back he,Int.cast_ite,Int.cast_neg,unit_jump hw he]
    simp [crossing,he]
    split_ifs <;> first | tauto | simp_all
  · simp [crossing,he,jump_zero hw he]

def geoScore (V : Box) (T : Tile) (t : ℝ) (e : FreeEvent) : ℤ :=
  match moveOrigin e with
  | some (x,y) => segCross V T (st x t) (st y t)
  | none => 0

theorem geo_event (hw : Fits W V T) (ho : z₀.ok I) (t : ℝ) :
    (geoScore V T t z₀:ℝ) = sgn T.f * W.move V (t,z₀) := by
  cases z₀ with
  | pin => simp [geoScore,moveOrigin,Avg.Patch.move]
  | move x hor l k l' k' =>
    have hn := (ordMove_conserves l k l' k' ho.2.2).2.2
    rw [move_eq,geoScore,moveOrigin]
    by_cases h : l'.n < l.n
    · rw [if_pos h,show l.n-l'.n=1 by omega]
      simp only [straight hw,Int.cast_one];split <;> simp
    · rw [if_neg h,show l.n-l'.n= -1 by omega]
      simp only [straight_back hw,Int.cast_neg,Int.cast_one];split <;> simp

#print axioms geo_event
end FH.QG.SH.MF.Tr.R12
