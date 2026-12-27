/- A hit in a face patch places all tangential coordinates inside the candidate. -/
import FH.P12_Inside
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

theorem Fits.x_mem (h : Fits W V T) (hr : rx W V x.1) :
    V.x1 ≤ x.1 ∧ x.1 < V.x1+V.L1 := by
  rw [rx_int,Finset.mem_Ico] at hr
  have := h.left
  have := h.right
  omega

theorem Fits.y_mem (h : Fits W V T) (hr : ry W V x.2) :
    V.x2 ≤ x.2 ∧ x.2 < V.x2+V.L2 := by
  rw [ry_int,Finset.mem_Ico] at hr
  have := h.front
  have := h.back
  omega

theorem Fits.t_mem (h : Fits W V T) (hr : rt W V u.time) (hl : live V u) :
    V.t0 < u.time ∧ u.time < V.t1 := by
  unfold rt at hr
  exact ⟨lt_of_le_of_ne (by linarith [h.down]) hl.1.symm,
    by unfold Box.t1;linarith [h.up]⟩

theorem Fits.in_plane (h : Fits W V T) (hh : hit W V (FH.pt u)) (hl : live V u) :
    (axisOf T.f ≠ 0 → V.x1 ≤ u.site.1 ∧ u.site.1 < V.x1+V.L1) ∧
    (axisOf T.f ≠ 1 → V.x2 ≤ u.site.2 ∧ u.site.2 < V.x2+V.L2) ∧
    (axisOf T.f ≠ 2 → V.t0 < u.time ∧ u.time < V.t1) := by
  rw [←h.dir]
  unfold hit at hh
  split_ifs at hh with h₁ h₂
  · exact ⟨fun hn => False.elim (hn h₁),fun _ => h.y_mem hh.1,fun _ => h.t_mem hh.2 hl⟩
  · exact ⟨fun _ => h.x_mem hh.1,fun hn => False.elim (hn h₂),fun _ => h.t_mem hh.2 hl⟩
  · exact ⟨fun _ => h.x_mem hh.1,fun _ => h.y_mem hh.2,fun hn => by omega⟩

theorem shortly {x y : ℤ} {d : ℕ} (hd : 16 ≤ d) :
    (|(x:ℝ)-(y-1/2)| ≤ 4 → x < y+d) ∧
      (|(x:ℝ)-(y+d-1/2)| ≤ 4 → y ≤ x) := by
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  constructor <;> intro h <;> rw [abs_le] at h
  · exact_mod_cast (show (x:ℝ)<y+d by linarith)
  · exact_mod_cast (show (y:ℝ)≤x by linarith)

#print axioms Fits.in_plane
end FH.QG.SH.MF.Tr.R12
