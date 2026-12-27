/- Coordinate chart for the two half-open tangential intervals. -/
import FH.P12_Frame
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

def lateral (o : Fin 3) (x : V3) := if o = 1 then x.1+1/2 else x.2.1+1/2
def lift (o : Fin 3) (x : V3) := if o = 2 then x.1+1/2 else x.2.2
def low (W : Panel) (V : Box) := if W.dir = 2 then 0 else W.start V
def high (W : Panel) (V : Box) := if W.dir = 2 then 0 else W.stop V

theorem offsets (hd : 0 ≤ W.dt) (V : Box) :
    0 ≤ low W V ∧ low W V ≤ 2 ∧ 0 ≤ high W V ∧ high W V ≤ 2 := by
  have hs : 0 ≤ W.start V := sub_nonneg.mpr (Int.floor_le _)
  have hu : W.start V < 1 := by unfold Avg.Patch.start;linarith [Int.lt_floor_add_one (V.t0+W.t)]
  unfold low high
  split_ifs
  · norm_num
  unfold Avg.Patch.stop
  exact ⟨hs,by linarith,add_nonneg hs (sub_nonneg.mpr (Nat.floor_le hd)),
    by linarith [Nat.lt_floor_add_one W.dt]⟩

theorem gate_iff (W : Panel) (V : Box) (z : V3) :
    hit W V z ↔ Gate (W.index V) W.along W.tall (low W V) (high W V)
      (lateral W.dir z) (lift W.dir z) := by
  have et : (⌊V.t0+W.t⌋:ℝ) + W.start V = V.t0+W.t := W.moment_eq V
  have et' : (⌊V.t0+W.t⌋:ℝ) + ⌊W.dt⌋₊ + W.stop V = V.t0+W.t+W.dt := by
    unfold Avg.Patch.stop;linarith
  have hw : W.dir = 0 ∨ W.dir = 1 ∨ W.dir = 2 := by omega
  rcases hw with hw|hw|hw <;>
    simp [hit,Gate,low,high,lateral,lift,Avg.Patch.index,Avg.Patch.origin,
      Avg.Patch.along,Avg.Patch.tall,rot,hw,rx,ry,rt,et,et',and_assoc]
  tauto

#print axioms gate_iff
end FH.QG.SH.MF.Tr.R12
