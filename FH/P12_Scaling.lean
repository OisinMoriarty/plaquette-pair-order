/- Uniform room for the discrete depth and threshold, with all constants selected before the gauge. -/
import FH.P12_Discrete
import FH.SH_KSeason
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH FH.QG.SH.MF FH.QG.SH.MF.Tr
local notation "er" => ENNReal.ofReal
variable {Y : Fixd} {rk : RankRule} {c : Case} {w : Wit}
variable {A B C D J K L M N V U W α β γ δ ε κ r s t σ : ℝ}
variable {R : Patch} {S : Finset Pos} {o : Fin 3} {n m : ℕ}

def budget (β κ D : ℝ) := β*D^(-κ)
def cutoff (a κ D : ℝ) := a*D^(-κ)

theorem affords (hD : 1 ≤ D) (hk : 0 < κ) (ha : s ≤ 1) (hb : 0 ≤ β)
    (hr : D^(4*κ) ≤ β*s) :
    1 ≤ budget β κ D ∧ D^(2*κ) ≤ budget β κ D * cutoff s κ D := by
  have hp := zero_lt_one.trans_le hD
  have h := mul_le_of_le_one_right hb ha
  constructor
  · have h₁ := Real.rpow_le_rpow_of_exponent_le hD (show κ ≤ 4*κ by linarith)
    rw [budget,Real.rpow_neg hp.le,←div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (h₁.trans (hr.trans h))
  · have h₁ := mul_le_mul_of_nonneg_right hr (show 0 ≤ D^(-κ)*D^(-κ) by positivity)
    rw [←Real.rpow_add hp] at h₁
    rw [←Real.rpow_add hp,show 4*κ+(-κ + -κ) = 2*κ by ring] at h₁
    exact h₁.trans_eq (by unfold budget cutoff;rw [Real.rpow_add hp];ring)

theorem setup (hy : FixOk Y) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, Thin.slabPrice (256*C) Y.P₀.σ * D^Y.P₀.σ ≤
      ε/128 * D^(2*Y.κd) := by
  have hs := hy.g11.1
  have h : Y.P₀.σ < 2*Y.κd := by linarith [hy.g8.1,hy.g11.2.2.2.2.2.2]
  have hp : 0 < Thin.slabPrice (256*C) Y.P₀.σ := by unfold Thin.slabPrice;positivity
  filter_upwards [grow h (show 0 < ε/128 / Thin.slabPrice (256*C) Y.P₀.σ by positivity)] with D hd
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm] at hd
  exact hd

theorem cut_bill (hD : 1 ≤ D) (hk : 0 < κ) (hs : (S.card:ℝ) ≤ 4096*D^3) (a : ℝ) :
    (S.card:ℝ)*cutoff a κ D^2 ≤ 4096 * (D^(-κ/2)*(a^2*D^3)) := by
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
  rw [cutoff,mul_pow,sq (D^(-κ)),←Real.rpow_add (zero_lt_one.trans_le hD)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD
    (show -κ + -κ ≤ -κ/2 by linarith)) (by positivity : 0 ≤ 4096*D^3*a^2)).trans_eq
      (by ring) |>.trans' (le_of_eq (by ring))

#print axioms affords
#print axioms setup
#print axioms cut_bill
end FH.QG.SH.Gauge
