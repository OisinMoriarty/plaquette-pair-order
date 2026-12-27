/- Only countably many exact temporal shifts are exceptional for each fixed history. -/
import FH.P12_Candidate
import FH.BP_Strip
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

theorem skip (t : ℝ) : ∀ᵐ v : V3 ∂volume, v.2.2 ≠ t := by
  rw [ae_iff]
  have e : {v : V3 | ¬v.2.2 ≠ t} = (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({t} : Set ℝ)) := by
    ext v
    simp
  rw [e,BP.vol3]
  simp

theorem clear_ae (G : Graph) (fl : FreeList) (ph : Phase) (x : V3) (u : ℝ) (hu : 0 < u) :
    ∀ᵐ v : V3 ∂volume, Clear (cand ph x u v) G fl := by
  have hn (i : Fin G.N) : ∀ᵐ v : V3 ∂volume, live (cand ph x u v) (G.node i) := by
    filter_upwards [skip ((G.node i).time - x.2.2 + u/2),
      skip ((G.node i).time - x.2.2 - u/2)] with v h₁ h₂
    simp only [live,cand,Box.t1,if_pos hu]
    exact ⟨fun h => h₁ (by linarith),fun h => h₂ (by linarith)⟩
  have hf (i : Fin fl.1) : ∀ᵐ v : V3 ∂volume, fl.2.1 i ≠ (cand ph x u v).t0 := by
    filter_upwards [skip (fl.2.1 i - x.2.2 + u/2)] with v h
    simp only [cand]
    exact fun he => h (by linarith)
  filter_upwards [ae_all_iff.mpr hn,ae_all_iff.mpr hf] with v h₁ h₂
  exact ⟨h₁,h₂⟩

theorem cube_meas (κ u : ℝ) : MeasurableSet (cubeS κ u) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem cube_vol (κ u : ℝ) : volume (cubeS κ u) = er (2*κ*u)^3 := by
  rw [cubeS,BP.vol3,Real.volume_Icc,show κ*u- -(κ*u)=2*κ*u by ring]
  ring

#print axioms clear_ae
#print axioms cube_vol
end FH.QG.SH.MF.Tr.R12
