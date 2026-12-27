/- Free bonds have constant tangential coordinates, so no tangential boundary error is due. -/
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

theorem jump_zero (hw : Fits W V T) (he : W.dir ≠ direction hor) (x : Site) (t : ℝ) :
    jump V T.f (st x t) (st (nbr x hor) t) = 0 := by
  rw [hw.dir] at he
  cases hor <;> cases hf : T.f <;>
    simp [axisOf,direction,hf,jump,dist,st,nrm,nbr] at he ⊢

theorem along_hit (he : W.dir = direction hor) (s t : ℝ) :
    hit W V (along (st x t) (st (nbr x hor) t) s) ↔ hit W V (st (nbr x hor) t) := by
  cases hor <;> simp [direction,he,along,hit,st,nbr]

theorem along_back (he : W.dir = direction hor) (s t : ℝ) :
    hit W V (along (st (nbr x hor) t) (st x t) s) ↔ hit W V (st (nbr x hor) t) := by
  cases hor <;> simp [direction,he,along,hit,st,nbr]

def place (x : Site) (t : ℝ) := Node.phys x t .e .e 0 none

theorem unit_short (x : Site) (t : ℝ) (hor : Bool) :
    Short (place x t) (place (nbr x hor) t) := by
  cases hor <;> constructor <;> simp [place,Node.site,Node.time,nbr]

theorem unit_inc (he : W.dir = direction hor) (x : Site) :
    diffN W.dir x (nbr x hor) = 1 ∧ upperEnd x (nbr x hor) = nbr x hor := by
  cases hor <;> simp [diffN,siteN,he,direction,upperEnd,nbr]

theorem unit_jump (hw : Fits W V T) (he : W.dir = direction hor) (x : Site) (t : ℝ) :
    (jump V T.f (st x t) (st (nbr x hor) t):ℝ) =
      if siteN W.dir (nbr x hor) = planeN W V then sgn T.f else 0 := by
  have h := spatial_jump hw (by rw [he]; cases hor <;> decide) (unit_short x t hor)
  change (jump V T.f (st x t) (st (nbr x hor) t):ℝ) = sgn T.f *
    ((if siteN W.dir (upperEnd x (nbr x hor)) = planeN W V then
      diffN W.dir x (nbr x hor) else 0 : ℤ):ℝ) at h
  rw [h,(unit_inc he x).1,(unit_inc he x).2]
  split <;> simp

#print axioms unit_jump
end FH.QG.SH.MF.Tr.R12
