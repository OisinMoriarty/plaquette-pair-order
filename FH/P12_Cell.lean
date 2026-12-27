/- One fixed lattice anchor can receive shifts from a measurable box of volume at most 512³.
   No measurability of an arbitrary rank-dependent exclusion test is used. -/
import FH.P12_Hyperplane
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
variable {c : Case} {w : Wit} {R : Patch} {Y₀ : Fixd} {rk₀ : FH.B.RankRule}
variable {J K ε σ ξ : ℝ}
open Gauge
variable {ph : Phase} {X₀ v₀ : V3} {d₀ u₀ κ κ₀ ξ₀ : ℝ} {ρ : RCand} {j : ℕ}
open Classical

def predicted (W : Panel) (x : V3) (u : ℝ) (p : Pos) : V3 :=
  let z := rot W.dir p
  ((z.1:ℝ)-W.x-x.1-1/2+(Lof u:ℝ)/2,
   (z.2.1:ℝ)-W.y-x.2.1-1/2+(Lof u:ℝ)/2,
   (z.2.2:ℝ)-x.2.2+u/2-W.t)

def span (y : ℝ) : Set ℝ := Set.Icc (y-256) (y+256)

def capture (W : Panel) (x : V3) (u : ℝ) (p : Pos) :=
  let y := predicted W x u p
  span y.1 ×ˢ (span y.2.1 ×ˢ span y.2.2)

theorem capture_ms (W : Panel) (x : V3) (u : ℝ) (p : Pos) :
    MeasurableSet (capture W x u p) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem capture_vol (W : Panel) (x : V3) (u : ℝ) (p : Pos) :
    volume (capture W x u p) = er 512^3 := by
  have h (y : ℝ) : volume (span y) = er 512 := by
    rw [span,Real.volume_Icc];congr 1;ring
  simp only [capture,BP.vol3,h]
  ring

theorem caught (W : Panel) (ph : Phase) (x : V3) (u : ℝ) (v : V3) :
    v ∈ capture W x u (W.index (cand ph x u v)) := by
  have h₁ := abs_le.mp (rndR_near ph.o.1 ph.up1 (x.1 + 1/2 + v.1 - (Lof u:ℝ)/2))
  have h₂ := abs_le.mp (rndR_near ph.o.2 ph.up2 (x.2.1 + 1/2 + v.2.1 - (Lof u:ℝ)/2))
  have h₃ := Int.floor_le (x.2.2 + v.2.2 - u/2 + W.t)
  have h₄ := Int.lt_floor_add_one (x.2.2 + v.2.2 - u/2 + W.t)
  simp only [capture,predicted,Avg.Patch.index,rot_rot,Avg.Patch.origin,cand,Int.cast_add,
    span,Set.mem_prod,Set.mem_Icc]
  exact ⟨⟨by linarith only [h₁],by linarith only [h₁]⟩,
    ⟨by linarith only [h₂],by linarith only [h₂]⟩,by linarith only [h₃],by linarith only [h₄]⟩

#print axioms capture_vol
#print axioms caught
end FH.QG.SH.MF.Tr.R12
