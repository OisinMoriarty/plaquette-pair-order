/- Convert the all-points physical room assumption into the precise six margins needed on the lattice. -/
import FH.P12_Reach
import FH.SH_KLaw
import FH.SH_JMargin
import FH.SH_JDepth
import FH.BP_Room
import FH.AE_Stmt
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

def Room (Q V : Box) (d : ℝ) := ∀ z ∈ V.set, Q.deep z d

theorem ends (hh : Room Q V D) (hd : 0 ≤ D) :
    (Q.x1 + D ≤ V.x1 ∧ V.x1 + (V.L1:ℝ) + D ≤ Q.x1 + (Q.L1:ℝ)) ∧
    (Q.x2 + D ≤ V.x2 ∧ V.x2 + (V.L2:ℝ) + D ≤ Q.x2 + (Q.L2:ℝ)) ∧
    (Q.t0 + D ≤ V.t0 ∧ V.t1 + D ≤ Q.t1) := by
  have hn : V.t0 ≤ V.t1 := le_add_of_nonneg_right V.hlen.le
  have a := BP.deep_faces hd (hh (V.x1-1/2,V.x2-1/2,V.t0) (by
    simp only [Box.set,Set.mem_setOf_eq]; constructor <;> repeat' first | constructor | linarith))
  have b := BP.deep_faces hd (hh (V.x1+V.L1-1/2,V.x2+V.L2-1/2,V.t1) (by
    simp only [Box.set,Set.mem_setOf_eq]; constructor <;> repeat' first | constructor | linarith))
  simp only at a b
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem panel_room (hw : Fits W V T) (hh : Room Q V D) (hd : 0 ≤ D) :
    (Q.x1+D ≤ V.x1+(W.x:ℝ) ∧ V.x1+(W.x:ℝ)+W.w+D ≤ Q.x1+(Q.L1:ℝ)) ∧
    (Q.x2+D ≤ V.x2+(W.y:ℝ) ∧ V.x2+(W.y:ℝ)+W.h+D ≤ Q.x2+(Q.L2:ℝ)) ∧
    (Q.t0+D ≤ V.t0+W.t ∧ V.t0+W.t+W.dt+D ≤ Q.t1) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := ends hh hd
  have a' : (0:ℝ) ≤ W.x := by exact_mod_cast hw.left
  have b' : (W.x:ℝ)+W.w ≤ V.L1 := by exact_mod_cast hw.right
  have c' : (0:ℝ) ≤ W.y := by exact_mod_cast hw.front
  have d' : (W.y:ℝ)+W.h ≤ V.L2 := by exact_mod_cast hw.back
  unfold Box.t1 at f
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith [hw.down],
    by unfold Box.t1;linarith [hw.up]⟩

#print axioms panel_room
end FH.QG.SH.MF.Tr.R12
