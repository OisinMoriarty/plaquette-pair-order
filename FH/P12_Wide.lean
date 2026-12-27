/- The size hypotheses needed for the face embedding follow from B divisibility, even when B = b₀. -/
import FH.P12_Tiles
import FH.AE_All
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

def ratioK (Y : Fixd) := 2*(Y.P₀.K:ℝ)^2

theorem ratioK_pos (hy : FixOk Y₀) : 0 < ratioK Y₀ := by
  have h : 0 < Y₀.P₀.K := lt_of_lt_of_le (by norm_num) hy.kk.2.1
  unfold ratioK
  positivity

theorem grain (hy : FixOk Y₀) : 256 ≤ Y₀.P₀.B := by
  obtain ⟨n, hn⟩ := hy.bb.2
  exact Nat.le_of_dvd (by rw [hn];positivity) hy.bb.1

theorem level (hy : FixOk Y₀) (hs : SameP Y₀.P₀ P) (hb : ratioK Y₀ * Y₀.P₀.B ≤ D)
    (hr : ρ.Ok P D ξ κ₀ Q) (hj : j ≤ lastLevel P.B ρ.u) :
    D ≤ ratioK Y₀ * ρ.u ∧ 256 ≤ ρ.u/2^j ∧ ρ.u/2^j ≤ ρ.u := by
  have hk : P.K = Y₀.P₀.K := hs.2.2.2.2.2.2.2.2.2
  have he : P.B = Y₀.P₀.B := hs.2.2.2.2.2.2.2.2.1
  have hh := hr.1
  rw [hk] at hh
  have hK := ratioK_pos hy
  have hd : D ≤ ratioK Y₀ * ρ.u := by rw [mul_comm];exact (div_le_iff₀ hK).mp hh
  have hB : 256 ≤ P.B := he.symm ▸ grain hy
  have hB' : 0 < P.B := by omega
  have hu : (P.B:ℝ) ≤ ρ.u := by
    rw [he]
    exact (mul_le_mul_iff_right₀ hK).mp (hb.trans hd)
  have hp : 0 ≤ ρ.u := (Nat.cast_nonneg _).trans hu
  have h₁ := (FH.Fin.lastLevel_spec P.B ρ.u hB' hu).1
  have h₂ : (2:ℝ)^j ≤ 2^lastLevel P.B ρ.u := pow_le_pow_right₀ (by norm_num) hj
  exact ⟨hd,(show (256:ℝ) ≤ P.B by exact_mod_cast hB).trans (h₁.trans
    (div_le_div_of_nonneg_left hp (by positivity) h₂)),
    div_le_self hp (one_le_pow₀ (by norm_num))⟩

theorem wide (hu : 256 ≤ u₀) (ph : Phase) (x v : V3) : Wide (cand ph x u₀ v) := by
  have hl : 16 ≤ Lof u₀ := by
    exact_mod_cast (show (16:ℝ) ≤ Lof u₀ by linarith [(abs_le.mp (Lof_near (by linarith : 0 ≤ u₀))).1])
  exact ⟨hl,hl,by simp [cand,show 0 < u₀ by linarith];linarith⟩

#print axioms level
#print axioms wide
end FH.QG.SH.MF.Tr.R12
