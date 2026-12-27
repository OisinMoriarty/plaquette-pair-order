/- Half-open tile footprints paired with the correct face plane lie in the closed candidate. -/
import FH.P12_Protect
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

theorem Fits.along_x (h : Fits W V T) (hx : rx W V s) :
    (V.x1:ℝ)-1/2 ≤ s ∧ s ≤ V.x1+V.L1-1/2 := by
  have h₁ : 0 ≤ (W.x:ℝ) := by exact_mod_cast h.left
  have h₂ : (W.x:ℝ)+W.w ≤ V.L1 := by exact_mod_cast h.right
  unfold rx at hx;push_cast at hx
  constructor <;> linarith

theorem Fits.along_y (h : Fits W V T) (hy : ry W V s) :
    (V.x2:ℝ)-1/2 ≤ s ∧ s ≤ V.x2+V.L2-1/2 := by
  have h₁ : 0 ≤ (W.y:ℝ) := by exact_mod_cast h.front
  have h₂ : (W.y:ℝ)+W.h ≤ V.L2 := by exact_mod_cast h.back
  unfold ry at hy;push_cast at hy
  constructor <;> linarith

theorem Fits.along_t (h : Fits W V T) (ht : rt W V s) :
    V.t0 ≤ s ∧ s ≤ V.t1 := by
  unfold rt at ht
  rw [Box.t1]
  constructor <;> linarith [h.down,h.up]

theorem Fits.in_box (h : Fits W V T) (hn : nrm T.f u₁ = facePlane V T.f) (hh : hit W V u₁) :
    u₁ ∈ V.set := by
  have hx := Nat.cast_nonneg (α:=ℝ) V.L1
  have hy := Nat.cast_nonneg (α:=ℝ) V.L2
  have hz : V.t0 < V.t1 := by unfold Box.t1;linarith [V.hlen]
  rw [hit,h.dir] at hh
  simp only [Box.set,Set.mem_setOf_eq]
  cases he : T.f <;> simp [he,nrm,facePlane,axisOf] at hn hh
  · exact ⟨by linarith,by linarith,(h.along_y hh.1).1,(h.along_y hh.1).2,h.along_t hh.2⟩
  · exact ⟨by linarith,by linarith,(h.along_y hh.1).1,(h.along_y hh.1).2,h.along_t hh.2⟩
  · exact ⟨(h.along_x hh.1).1,(h.along_x hh.1).2,by linarith,by linarith,h.along_t hh.2⟩
  · exact ⟨(h.along_x hh.1).1,(h.along_x hh.1).2,by linarith,by linarith,h.along_t hh.2⟩
  · exact ⟨(h.along_x hh.1).1,(h.along_x hh.1).2,(h.along_y hh.2).1,(h.along_y hh.2).2,
      hn.ge,by linarith⟩
  · exact ⟨(h.along_x hh.1).1,(h.along_x hh.1).2,(h.along_y hh.2).1,(h.along_y hh.2).2,
      by linarith,hn.le⟩

#print axioms Fits.in_box
end FH.QG.SH.MF.Tr.R12
