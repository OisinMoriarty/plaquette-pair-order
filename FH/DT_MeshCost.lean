/-
The moment inequality on the actual tilted histories and the conversion between mesh size and spatial measure.
-/
import FH.DT_Reserve
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

structure Tilt (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (w : V3_D) (A' C₃ V : ℝ) : Prop where
  size : Rows.Shape P m
  meas : MeasT Φ m
  slack : 4*|C₃| * V3_D.sq w * (m:ℝ)^3 + (m:ℝ)^(2+P.σ) ≤ A'
  low : lower (P.p * (m:ℝ)^3 - A') (Zper P Φ m w)
  high : upper (Zper P Φ m ((2:ℝ) • w))
      (P.p * (m:ℝ)^3 + C₃ * V3_D.sq ((2:ℝ) • w) * (m:ℝ)^3 + V * (m:ℝ)^(2+P.σ))

theorem Tilt.nn (a : Tilt P Φ m w A' C₃ V) : 0 ≤ A' := by
  have u : 0 ≤ V3_D.sq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans (by positivity) a.slack

structure Moment0 (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (C : ℝ) (i : ℕ)
    (Y : THist → ℝ) : Prop where
  meas : HM (fun h => er (Y h))
  cost : ZperF P Φ m 0 (fun h => er (Real.exp (2*(Y h/C)))) ≤
    er (Real.exp (P.p*(m:ℝ)^3 + C*reserve P m (Nat.log 2 m - i)))

theorem Moment0.pay {Y : THist → ℝ} (y : Moment0 P Φ m C i Y)
    (a : Tilt P Φ m w A' C₃ V) (hC : 0 < C) :
    ZperF P Φ m w (fun h => er (Y h)) ≤
      er (price C V * (A' + reserve P m (Nat.log 2 m - i))) * Zper P Φ m w := by
  have z := support a.size a.meas a.slack a.low a.high hC (X:=fun h => Y h / C) y.cost
  have s : (fun h => er (Y h)) = (fun h => er C * er (Y h/C)) := by
    funext h
    rw [← ENNReal.ofReal_mul hC.le,mul_div_cancel₀ _ hC.ne']
  rw [s,zf_smul _ ENNReal.ofReal_ne_top]
  exact er_smul hC.le z (le_of_eq (mul_assoc _ _ _).symm)

def norm := 2 * (b₀ : ℝ)^2

theorem norm_nn : 0 ≤ norm := by unfold norm; positivity

theorem normalize (hd : b₀ ∣ m) (lv : Level m L j N) :
    (m:ℝ)^3 ≤ denom m L * norm := by
  have u : (m:ℝ) ≤ L * 2 := by
    rw [← period m L]
    exact mul_le_mul_of_nonneg_left lv.unit (by positivity)
  have p : ((m/b₀:ℕ):ℝ)*b₀ = m := by exact_mod_cast Nat.div_mul_cancel hd
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_left u (sq_nonneg (m:ℝ))).trans_eq ?_
  unfold denom norm
  calc
    _ = (((m/b₀:ℕ):ℝ)*b₀)^2 * (L * 2) := by rw [p]
    _ = _ := by ring

theorem normalized {D X M : ℝ} {Z : ℝ≥0∞} (hd : b₀ ∣ m) (lv : Level m L j N)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hM : M ≤ D * (m:ℝ)^3 * X) :
    er M * Z ≤ er (denom m L) * (er (D * norm * X) * Z) := by
  rw [← mul_assoc,← ENNReal.ofReal_mul (by unfold denom; positivity)]
  refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hM.trans ?_)) _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (normalize hd lv) hD) hX).trans_eq
    (by ring)
end Net
end FH.DT
#print axioms FH.DT.Net.Moment0.pay
#print axioms FH.DT.Net.normalize

