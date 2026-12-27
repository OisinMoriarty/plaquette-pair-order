/- Collect all costs at the enlarged scalar allowance. -/
import FH.P12_Prices
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH FH.QG.SH.MF FH.QG.SH.MF.Tr
local notation "er" => ENNReal.ofReal
variable {Y : Fixd} {rk : RankRule} {c : Case} {w : Wit}
variable {A B C D J K L M N V U W α β γ δ ε κ r s t σ : ℝ}
variable {R : Patch} {S : Finset Pos} {o : Fin 3} {n m : ℕ}

namespace Coefficients
variable (h : Coefficients K σ α B C M ε)
include h

theorem combine (ha : A ≤ U) (hv : V*r^(σ-1) ≤ U)
    (hp : L ≤ 2*seriesC σ*(pinPrice α B*A)) (hc : W ≤ 4096*U) :
    2*Patch.freeC σ K*Patch.rate (2*(factor (256*C) ε*(fixedA α*A)))
      (2*(factor (256*C) ε*(fixedB B*V))+16*(M*V)) σ r + 12*L +
    4*((2*seriesC σ*(M*V))*r^(σ-1) +
      (W+196608/ε*Patch.rate (fixedA α*A) (fixedB B*V) σ r)) ≤ lattice K σ α B C M ε*U := by
  have hf := Patch.freeC_pos h.sigma h.reach
  have hs := zero_lt_one.trans_le (series_le h.sigma)
  have hx := zero_lt_one.trans_le (pinPrice_one h.quad h.side)
  have hα := zero_lt_one.trans_le (fixedA_le h.quad)
  have hb : 0 < fixedB B := by linarith [fixedB_le h.side]
  have he := h.price
  have hm := h.count
  have h₁ := mul_le_mul_of_nonneg_left (h.raw ha hv) (by positivity : 0 ≤ 2*Patch.freeC σ K)
  have h₂ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*seriesC σ*pinPrice α B)
  have h₃ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*seriesC σ*M)
  have h₄ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 196608/ε*fixedA α)
  have h₅ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 196608/ε*fixedB B)
  unfold lattice
  unfold Patch.rate at h₁ ⊢
  linarith only [hp,hc,h₁,h₂,h₃,h₄,h₅]

end Coefficients
#print axioms Coefficients.combine
end FH.QG.SH.Gauge
