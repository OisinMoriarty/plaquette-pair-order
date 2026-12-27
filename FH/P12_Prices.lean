/- Common price for all modes. Its coefficients do not depend on the limiting gauge. -/
import FH.P12_PinCost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH FH.QG.SH.MF FH.QG.SH.MF.Tr
local notation "er" => ENNReal.ofReal
variable {Y : Fixd} {rk : RankRule} {c : Case} {w : Wit}
variable {A B C D J K L M N V U W α β γ δ ε κ r s t σ : ℝ}
variable {R : Patch} {S : Finset Pos} {o : Fin 3} {n m : ℕ}

/-- The linear combination of the two volume costs prior to pin charges. -/
def basic (α B C M ε : ℝ) :=
  2*factor (256*C) ε*fixedA α + (2*factor (256*C) ε*fixedB B + 16*M)

/-- The lattice constant, paid in units of the desired total allowance. -/
def lattice (K σ α B C M ε : ℝ) :=
  2*Patch.freeC σ K * basic α B C M ε + 24*seriesC σ*pinPrice α B +
    4*(2*seriesC σ*M + (4096+196608/ε*(fixedA α+fixedB B)))

structure Coefficients (K σ α B C M ε : ℝ) : Prop where
  reach : 0 ≤ K
  sigma : 0 < σ
  quad : 0 < α
  side : 0 < B
  charge : 0 < C
  count : 0 < M
  price : 0 < ε

namespace Coefficients
variable (h : Coefficients K σ α B C M ε)
include h

theorem low : 0 < basic α B C M ε := by
  have ha := zero_lt_one.trans_le (fixedA_le h.quad)
  have hb : 0 < fixedB B := by linarith [fixedB_le h.side]
  have hf := factor_pos (show 0 ≤ 256*C by linarith [h.charge]) h.price
  have hm := h.count
  unfold basic;positivity

theorem strong : Patch.freeC σ K * basic α B C M ε ≤ lattice K σ α B C M ε := by
  have hs := zero_lt_one.trans_le (series_le h.sigma)
  have hp := zero_lt_one.trans_le (pinPrice_one h.quad h.side)
  have hf := Patch.freeC_pos h.sigma h.reach
  have ha := zero_lt_one.trans_le (fixedA_le h.quad)
  have hb : 0 < fixedB B := by linarith [fixedB_le h.side]
  have he := h.price
  have hm := h.count
  have hu := h.low
  unfold lattice
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_right (by linarith) hu.le

theorem pos : 0 < lattice K σ α B C M ε :=
  (mul_pos (Patch.freeC_pos h.sigma h.reach) h.low).trans_le h.strong

theorem raw (ha : A ≤ U) (hv : V*r^(σ-1) ≤ U) :
    Patch.rate (2*(factor (256*C) ε * (fixedA α*A)))
      (2*(factor (256*C) ε * (fixedB B*V)) + 16*(M*V)) σ r ≤ basic α B C M ε*U := by
  have hp := zero_lt_one.trans_le (fixedA_le h.quad)
  have hb : 0 < fixedB B := by linarith [fixedB_le h.side]
  have hf := factor_pos (show 0 ≤ 256*C by linarith [h.charge]) h.price
  have hm := h.count
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*factor (256*C) ε*fixedA α by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2*factor (256*C) ε*fixedB B + 16*M by positivity)
  unfold basic Patch.rate
  linarith only [h₁,h₂]

end Coefficients
#print axioms Coefficients.pos
#print axioms Coefficients.raw
end FH.QG.SH.Gauge
