/- The jump across a spatial plane is the signed coordinate difference attached to the positive site. -/
import FH.P12_CapStable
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

def siteN (o : Fin 3) (x : Site) := if o = 0 then x.1 else x.2
def planeN (W : Panel) (V : Box) := siteN W.dir (V.x1+W.x,V.x2+W.y)
def diffN (o : Fin 3) (x y : Site) := siteN o y-siteN o x

theorem at_plane (h : Fits W V T) (ho : W.dir ≠ 2) :
    facePlane V T.f = (planeN W V:ℝ)-1/2 := by
  rw [h.norm]
  have hd : W.dir = 0 ∨ W.dir = 1 := by omega
  rcases hd with h|h <;> simp [normal,planeN,siteN,h]

theorem coord_norm (hw : Fits W V T) (ho : W.dir ≠ 2) (x : Site) (t : ℝ) :
    nrm T.f (st x t) = (siteN W.dir x:ℝ) := by
  rw [hw.dir] at ho ⊢
  cases he : T.f <;> simp [he,axisOf,st,nrm,siteN] at ho ⊢

theorem step_eq (i a b : ℤ) (h : |b-a| ≤ 1) :
    (if a < i then (1:ℤ) else 0) - (if b < i then (1:ℤ) else 0) =
      if max a b = i then b-a else 0 := by
  rw [abs_le] at h
  split_ifs <;> omega

theorem signed_step (f : Face) (i a b : ℤ) (h : |b-a| ≤ 1) :
    ((side (inw f * ((a:ℝ)-(i-1/2))) - side (inw f * ((b:ℝ)-(i-1/2))) : ℤ):ℝ) =
      sgn f * ((if max a b = i then b-a else 0 : ℤ):ℝ) := by
  have ht (j : ℤ) : (0:ℝ) < -1 * ((j:ℝ)-(i-1/2)) ↔ j < i := by
    simpa using hi j i 0
  have hw : inw f = 1 ∨ inw f = -1 := by cases f <;> simp [inw]
  rw [←step_eq _ _ _ h,sgn,side,side]
  rcases hw with h₁|h₁
  · rw [h₁]
    simp only [lo]
    split_ifs <;> first | omega | norm_num
  · rw [h₁]
    simp only [ht]
    ring

theorem spatial_jump (hw : Fits W V T) (ho : W.dir ≠ 2) (h : Short u v) :
    (jump V T.f (FH.pt u) (FH.pt v) : ℝ) = sgn T.f *
      ((if siteN W.dir (upperEnd u.site v.site) = planeN W V then
        diffN W.dir u.site v.site else 0 : ℤ):ℝ) := by
  change (jump V T.f (st u.site u.time) (st v.site v.time) : ℝ) = _
  rw [jump,dist,dist,coord_norm hw ho,coord_norm hw ho,at_plane hw ho]
  have hs : |siteN W.dir v.site-siteN W.dir u.site| ≤ 1 := by
    unfold siteN;split <;> [exact h.x;exact h.y]
  rw [signed_step _ _ _ _ hs,diffN]
  unfold siteN upperEnd
  split <;> rfl

#print axioms spatial_jump
end FH.QG.SH.MF.Tr.R12
