/- Every allowed shift lands at a safe anchor, independently of the phase and the lattice origin. -/
import FH.P12_Anchors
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

variable {i l k : ℕ}

theorem prism_inside (hw : Fits W V T) (hh : Room Q V D) (hu : 22 + 2*(n:ℝ) ≤ D)
    (hi : i < n) (hj : j < W.along + 2*n) (hk : k < W.tall + 2*n) :
    Interior Q (rot W.dir (W.index V + at3 i j k)) := by
  obtain ⟨u,v,w,x,y,z⟩ := Avg.Patch.offsets hi hj hk
  obtain ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩,t₁,t₂⟩ := panel_room hw hh (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have ha := Int.floor_le (V.t0+W.t)
  have hb := Int.lt_floor_add_one (V.t0+W.t)
  have hc := Nat.floor_le hw.duration
  let e := rot W.dir (at3 i j k)
  have he : (0:ℝ) ≤ e.1 ∧ (e.1:ℝ) ≤ W.w + 2*(n:ℝ) ∧
      (0:ℝ) ≤ e.2.1 ∧ (e.2.1:ℝ) ≤ W.h + 2*(n:ℝ) ∧
      (0:ℝ) ≤ e.2.2 ∧ (e.2.2:ℝ) ≤ ⌊W.dt⌋₊ + 2*(n:ℝ) := by
    exact_mod_cast And.intro u (And.intro v (And.intro w (And.intro x (And.intro y z))))
  rw [Avg.Patch.index,rot_add,rot_rot]
  change Interior Q (W.origin V+e)
  constructor
  all_goals
    simp only [Avg.Patch.origin,Prod.fst_add,Prod.snd_add,Int.cast_add]
  · exact_mod_cast (show Q.x1+(20:ℝ) ≤ V.x1+W.x+e.1 by linarith)
  · exact_mod_cast (show (V.x1:ℝ)+W.x+e.1+20 ≤ Q.x1+(Q.L1:ℝ) by
      linarith [Nat.cast_nonneg (α:=ℝ) W.w])
  · exact_mod_cast (show Q.x2+(20:ℝ) ≤ V.x2+W.y+e.2.1 by linarith)
  · exact_mod_cast (show (V.x2:ℝ)+W.y+e.2.1+20 ≤ Q.x2+(Q.L2:ℝ) by
      linarith [Nat.cast_nonneg (α:=ℝ) W.h])
  · linarith
  · linarith

theorem belongs (hw : Fits W V T) (hh : Room Q V D) (hu : 22 + 2*(n:ℝ) ≤ D)
    (hn : 0 < n) : W.index V ∈ anchors Q W.dir n W.along W.tall := by
  have hm := prism_inside hw hh hu hn (j:=0) (k:=0) (by omega) (by omega)
  rw [show at3 0 0 0 = (0:Pos) by simp [at3_eq],add_zero] at hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,parentGrid_mem_of hm,rot_rot _ _⟩,?_⟩
  intro p hp i hi j hj k hk
  rw [Finset.mem_singleton.mp hp]
  exact prism_inside hw hh hu hi hj hk

#print axioms belongs
end FH.QG.SH.MF.Tr.R12
