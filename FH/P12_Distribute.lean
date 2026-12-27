/- Average against the actual shift law before taking a history expectation.
   A single majorant works for all three continuous residual shifts at a fixed integer index. -/
import FH.P12_Density
import FH.P12_Charged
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
variable {ι : Type} {f₀ g₀ : V3 → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
variable {F₀ G₀ : FreeList → V3 → ℝ≥0∞}

theorem scatter (hJ : 0 < J) (hκ : 0 < κ₀) (hk : κ₀ ≤ κ)
    (hd : 0 < D) (hu : D ≤ J*u₀) (W : Panel) (x : V3) (ph : Phase)
    (y : Pos → ℝ) (hy : ∀ p, 0 ≤ y p)
    (hf : ∀ᵐ v : V3 ∂volume, v ∈ cubeS κ u₀ →
      let p := W.index (cand ph x u₀ v)
      p ∈ S ∧ f₀ v ≤ er (y p)) :
    Env κ u₀ f₀ (er (spread J κ₀ / D^3 * ∑ p ∈ S, y p)) := by
  have hnn := div_nonneg (spread_pos hJ hκ).le (show 0 ≤ D^3 by positivity)
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hnn (hy i)]
  refine (Env.sum S (f:=fun p => (capture W x u₀ p).indicator fun _ => er (y p))
    (fun p _ => single hJ hκ hk hd hu W x p _)).shrink ?_
  rw [ae_restrict_iff' (cube_meas _ _)]
  filter_upwards [hf] with v hv hv'
  have h := hv hv'
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) h.1)
  rw [Set.indicator_of_mem (caught W ph x u₀ v)]
  exact h.2

theorem registered_cost (hJ : 0 < J) (hκ : 0 < κ₀) (hk : κ₀ ≤ κ)
    (hd : 0 < D) (hu : D ≤ J*u₀) (W : Panel) (x : V3) (ph : Phase)
    (y : Sheet) (hy : ∀ fl p, 0 ≤ y fl p) (hr : 0 ≤ r)
    (hp : Paid μ (fun fl => ∑ p ∈ S, y fl p) C)
    (hf : ∀ fl, μ.live fl → ∀ᵐ v : V3 ∂volume, v ∈ cubeS κ u₀ →
      let p := W.index (cand ph x u₀ v)
      p ∈ S ∧ F₀ fl v ≤ er (r^3*y fl p)) :
    Charged μ κ u₀ F₀ (spread J κ₀ / D^3 * (r^3*C)) := by
  refine Charged.from_paid ((hp.mul (show 0 ≤ r^3 by positivity)).mul
    (div_nonneg (spread_pos hJ hκ).le (by positivity))) fun fl hl => ?_
  rw [Finset.mul_sum (a:=r^3)]
  exact scatter hJ hκ hk hd hu W x ph (fun p => r^3*y fl p)
    (fun p => mul_nonneg (by positivity) (hy fl p)) (hf fl hl)

#print axioms registered_cost
end FH.QG.SH.MF.Tr.R12
