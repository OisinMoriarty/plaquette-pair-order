/- Vertical registration uses the right-continuous occupation convention at non-tied candidate clocks. -/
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

theorem past_diff (f : Face) (a b c : ℝ) (ha : a ≠ c) (hb : b ≠ c) :
    sgn f * (past c a - past c b) =
      ((side (inw f * (a-c)) - side (inw f * (b-c)):ℤ):ℝ) := by
  have he : inw f = 1 ∨ inw f = -1 := by cases f <;> simp [inw]
  unfold sgn past side
  rcases he with he|he <;> rw [he] <;>
    split_ifs <;> norm_num <;> linarith (config := {splitNe := true})

theorem time_plane (hw : Fits W V T) (ho : W.dir = 2) :
    facePlane V T.f = V.t0+W.t := by
  rw [hw.norm]
  simp [normal,ho]

theorem chron (hw : Fits W V T) (ho : W.dir = 2) (hu : live V u) (hv : live V v) :
    sgn T.f * (past (V.t0+W.t) u.time - past (V.t0+W.t) v.time) =
      (jump V T.f (FH.pt u) (FH.pt v):ℝ) := by
  have hf : T.f = .tlo ∨ T.f = .thi := by
    rw [hw.dir] at ho
    cases e : T.f <;> simp [e,axisOf] at ho ⊢
  rw [←time_plane hw ho]
  rcases hf with hf|hf
  · rw [hf];exact past_diff _ _ _ _ hu.1 hv.1
  · rw [hf];exact past_diff _ _ _ _ hu.2 hv.2

theorem temporal_iff (ho : W.dir = 2) (V : Box) (u : Node) :
    hit W V (FH.pt u) ↔ u.site ∈ W.sites V := by
  simp [hit,ho,FH.pt,rx_int,ry_int,Avg.Patch.sites]

def timeWire (W : Panel) (V : Box) (u v : Node) : ℝ :=
  let c := V.t0+W.t
  (if u.site ∈ W.sites V then past c u.time - past c (mid u v) else 0) +
    (if v.site ∈ W.sites V then past c (mid u v) - past c v.time else 0)

theorem timeWire_zero (he : past (V.t0+W.t) u.time = past (V.t0+W.t) v.time) :
    timeWire W V u v = 0 := by
  unfold timeWire
  simp only [past,mid] at he ⊢
  split_ifs at * <;> linarith

#print axioms chron
#print axioms timeWire_zero
end FH.QG.SH.MF.Tr.R12
