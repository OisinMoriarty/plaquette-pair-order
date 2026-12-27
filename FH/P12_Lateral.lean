/- The horizontal jump of a broken edge is assigned to its upper site and its exact midpoint time. -/
import FH.P12_Axis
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

open Classical in
def lateralWire (W : Panel) (V : Box) (u v : Node) : ℝ :=
  if W.active V (upperEnd u.site v.site) ∧ rt W V (mid u v)
    then diffN W.dir u.site v.site else 0

theorem active_iff (ho : W.dir ≠ 2) (V : Box) (x : Site) (t : ℝ) :
    W.active V x ∧ rt W V t ↔
      hit W V (st x t) ∧ siteN W.dir x = planeN W V := by
  have hw : W.dir = 0 ∨ W.dir = 1 := by omega
  rcases hw with hw | hw <;>
    simp [Avg.Patch.active,hit,hw,st,planeN,siteN,rx_int,ry_int] <;> tauto

open Classical in
theorem lateral_cross (hw : Fits W V T) (ho : W.dir ≠ 2) (h : Short u v) :
    sgn T.f * lateralWire W V u v =
      if hit W V (st (upperEnd u.site v.site) (mid u v))
        then (jump V T.f (FH.pt u) (FH.pt v):ℝ) else 0 := by
  simp only [lateralWire,active_iff ho,spatial_jump hw ho h]
  by_cases ht : hit W V (st (upperEnd u.site v.site) (mid u v))
  · rw [if_pos ht];simp [ht]
  · simp [ht]

theorem lateral_eq (hw : Fits W V T) (ho : W.dir ≠ 2) (h : Short u v)
    (hd : 4 ≤ D) (hl : D+4 ≤ L)
    (hm : W.index V ∉ bands (base W.dir u) L W.along W.tall) :
    sgn T.f * lateralWire W V u v = (rough W V T u v:ℝ) := by
  classical
  rw [lateral_cross hw ho h,rough]
  by_cases hj : jump V T.f (FH.pt u) (FH.pt v) = 0
  · simp [hj]
  rw [stable hw (jump_near h hj) hd hl hm _ (mid_close h hd)]
  split <;> simp

theorem lateral_le (hw : Fits W V T) (ho : W.dir ≠ 2) (h : Short u v) :
    |sgn T.f * lateralWire W V u v| ≤ 1 := by
  rw [lateral_cross hw ho h]
  split
  · exact_mod_cast jump_bound V T.f (FH.pt u) (FH.pt v)
  · norm_num

#print axioms lateral_eq
end FH.QG.SH.MF.Tr.R12
