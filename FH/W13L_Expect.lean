/-
FH.W13L_Expect. An explicit universal power 67 for summing the masked trials.
(Copy of FH.W13_Expect for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_AtTrial
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]

namespace Jet
open FH.W13.Jet
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → Jet α} {r : ℝ}
theorem expect (h : Coord f) (hr : 0 ≤ r) (hf : ∀ᵐ ω ∂μ, (f ω).nm ≤ r) :
    IntJ μ f ∧ (intJ μ f).nm ≤ r := by
  have hc : (∫⁻ ω, er (nm (f ω)) ∂μ) ≤ er r := by
    refine (lintegral_mono_ae (hf.mono fun _ x => ENNReal.ofReal_le_ofReal x)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact (int_nm h ENNReal.ofReal_ne_top hc).imp_right fun hm =>
    hm.trans_eq (ENNReal.toReal_ofReal hr)

theorem sum_const {ι : Type*} (s : Finset ι) (f : ι → Jet α) :
    (∑ i ∈ s, f i) vacant = ∑ i ∈ s, f i vacant := map_sum zeroProbe f s

theorem trial_sum {ι : Type*} [Fintype ι] {X : ι → Jet α} {z : ι → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, X i vacant = z i ∧ (X i).nm ≤ b)
    (hn : (Fintype.card ι : ℝ) ≤ r) :
    (∑ i, X i) vacant = ∑ i, z i ∧ (∑ i, X i).nm ≤ r * b := by
  refine ⟨(sum_const _ _).trans (Finset.sum_congr rfl fun i _ => (h i).1), ?_⟩
  refine (nm_sum _ _).trans ((Finset.sum_le_sum (fun i _ => (h i).2)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right hn hb
end Jet

open FH.C

def absorb (c : Cst) (B : ℝ) : ℝ := 10 * (1+price c B 1)^5
theorem cap_le (c : Cst) {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R) :
    2 * R^6 * capRatio c B R ≤ absorb c B * R^66 := by
  have pos : 0 ≤ R := zero_le_one.trans hR
  have h1 : 1 ≤ R^12 := one_le_pow₀ hR
  have h : max 1 (price c B R) ≤ (1 + price c B 1) * R^12 := by
    have hp := price_nn c 1 hB
    have eq : price c B R = price c B 1 * R^12 := by unfold price; ring
    rw [eq, add_mul, one_mul]
    exact max_le (h1.trans (le_add_of_nonneg_right (mul_nonneg hp (by positivity))))
      (le_add_of_nonneg_left (by positivity))
  unfold capRatio absorb
  calc
    _ ≤ 2 * R^6 * (5*((1+price c B 1)*R^12)^5) := by gcongr
    _ = _ := by ring

theorem cap_power (c : Cst) {B R : ℝ} {D : ℕ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (ha : absorb c B ≤ R) (hD : 67 ≤ D) :
    2 * R^6 * capRatio c B R ≤ R^D := by
  refine (cap_le c hB hR).trans ?_
  calc
    _ ≤ R * R^66 := mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hR) _)
    _ = R^67 := by rw [pow_succ' R 66]
    _ ≤ R^D := pow_le_pow_right₀ hR hD

#print axioms cap_power
#print axioms Jet.expect
end FH.W13.L
