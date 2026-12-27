/- A finite set of potential lattice anchors with a genuine prism margin, translated with the parent. -/
import FH.P12_Clearance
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

def parentGrid (Q : Box) : Finset Pos :=
  FH.QG.SH.MF.Tr.grid (Q.x1,Q.x2,Int.floor Q.t0) Q.L1 Q.L2 (Nat.ceil Q.len)

def anchors (Q : Box) (o : Fin 3) (n a b : ℕ) :=
  ((parentGrid Q).image (rot o)).filter (fun p : Pos => Margin Q {p} o n a b)

theorem safe (Q : Box) (o : Fin 3) (n a b : ℕ) :
    Margin Q (anchors Q o n a b) o n a b :=
  fun p hp => (Finset.mem_filter.mp hp).2 p (Finset.mem_singleton_self _)

theorem parentGrid_mem_of (h : Interior Q p) : p ∈ parentGrid Q := by
  rw [parentGrid,grid_mem]
  simp only
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · exact_mod_cast (show (⌊Q.t0⌋:ℝ) ≤ p.2.2 by linarith [Int.floor_le Q.t0])
  · unfold Box.t1 at f
    exact_mod_cast (show (p.2.2:ℝ) < ⌊Q.t0⌋ + ⌈Q.len⌉₊ by
      linarith [Int.lt_floor_add_one Q.t0,Nat.le_ceil Q.len])

theorem anchors_card (hq : Q.IsCube) (hs : Q.s = D) (hd : 512 ≤ D)
    (o : Fin 3) (n a b : ℕ) : ((anchors Q o n a b).card:ℝ) ≤ 4096*D^3 := by
  have hp : 0 < D := by linarith
  have h₁ := (abs_le.mp hq.2.2.1).2
  rw [hs] at h₁
  norm_num [b₀] at h₁
  have h₂ := Nat.ceil_lt_add_one Q.hlen.le
  have h₃ : (Q.L1:ℝ) ≤ 2*D := by linarith
  have h₄ : (Q.L2:ℝ) ≤ 2*D := by rwa [←hq.2.1]
  have h₅ : (⌈Q.len⌉₊:ℝ) ≤ 2*D := by linarith [hq.2.2.2]
  unfold anchors
  refine le_trans (b:=(↑(parentGrid Q).card:ℝ)) (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans Finset.card_image_le)) ?_
  rw [parentGrid,grid_card,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul h₃ h₄ (by positivity) (by positivity)) h₅
    (by positivity) (by positivity)).trans ?_
  linarith [show 0 < D^3 by positivity]

#print axioms anchors_card
end FH.QG.SH.MF.Tr.R12
