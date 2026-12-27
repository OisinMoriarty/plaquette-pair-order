/- A measurable family of history majorants can be summed over the actual countable phase law. -/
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

theorem bill_tsum [Countable ι] {g : ι → FreeList → ℝ≥0∞} (h : ∀ i, FM (g i)) (Q : Box) :
    bill Q (fun fl => ∑' i, g i fl) = ∑' i, bill Q (g i) := by
  unfold bill
  have u (n : ℕ) : (∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, ∑' i, g i ⟨n,ts,ev⟩) =
      ∑' i, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, g i ⟨n,ts,ev⟩ := by
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun ev => lintegral_tsum fun i => (h i n ev).aemeasurable
  rw [tsum_congr u,ENNReal.tsum_comm]

theorem law_tsum [Countable ι] {f : FreeList → ℝ≥0∞} {g : ι → FreeList → ℝ≥0∞}
    (h : Law Q f c₁) (hm : ∀ i, FM (g i)) :
    h.mean.E (fun fl => ∑' i, g i fl) = ∑' i, h.mean.E (g i) := by
  have h₁ (i : ι) : FM (fun fl => f fl * g i fl) := fun n ev => (h.borel n ev).mul (hm i n ev)
  simp only [Law.mean,weigh,←ENNReal.tsum_mul_left,div_eq_mul_inv]
  rw [bill_tsum h₁,ENNReal.tsum_mul_right]

theorem series_bound [Countable ι] {f : FreeList → ℝ≥0∞} {g : ι → FreeList → ℝ≥0∞}
    (h : Law Q f c₁) (hm : ∀ i, FM (g i)) {a : ι → ℝ≥0∞}
    (ha : ∑' i, a i = 1) (hc : ∀ i, h.mean.E (g i) ≤ c₂) :
    h.mean.E (fun fl => ∑' i, a i * g i fl) ≤ c₂ := by
  have m (i : ι) : FM (fun fl => a i * g i fl) := fun n ev => measurable_const.mul (hm i n ev)
  rw [law_tsum h m]
  refine (ENNReal.tsum_le_tsum (g:=fun i => a i * c₂) fun i => ?_).trans_eq ?_
  · have ht : a i ≠ ⊤ :=
      ENNReal.ne_top_of_tsum_ne_top (by simp [ha] : ∑' j, a j ≠ ⊤) i
    have e := h.mean.smul (a i).toReal (g i)
    rw [ENNReal.ofReal_toReal ht] at e
    exact e.le.trans (mul_le_mul_left' (hc i) _)
  · rw [ENNReal.tsum_mul_right,ha,one_mul]

#print axioms series_bound
end FH.QG.SH.MF.Tr.R12
