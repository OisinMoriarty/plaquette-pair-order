/-
Prescribed checkerboards in separated spatial classes at mesh times imply the exponential checkerboard count for arbitrary translates.
-/
import FH.DT_Flags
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

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

def Columns (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) [NeZero m] (C r t : ℝ) : Prop :=
  ∀ i < Nat.log 2 m, ∀ c : Hues i, ∀ g : flatRoots m (binsT m) i c → Bool,
    ZperF P Φ m 0 (fun h =>
      if ∀ x, g x = true → locks m (binsT m) i t c h x = true then 1 else 0) ≤
    er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i - r*((2:ℝ)^i)^2*tally g))

theorem cheap_ice (hr : 0 < r) (h : THist) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) :
    ∃ c : Hues i, 2*(ice m L t i h/(200/r)) ≤
      r * ((2:ℝ)^i)^2 * tally (locks m L i t c h) := by
  obtain ⟨c,hc⟩ := segment_le (hue i) (chip m L t i h)
  have y : ice m L t i h ≤ 100 * ((2:ℝ)^i)^2 * tally (locks m L i t c h) := by
    rw [lock_count]
    exact hc.trans (mul_le_mul_of_nonneg_right (hue_count i)
      (Finset.sum_nonneg fun x _ => chip_nn x))
  refine ⟨c,?_⟩
  rw [div_div_eq_mul_div]
  linarith [mul_le_mul_of_nonneg_left y hr.le]

theorem Columns.check (hσ : 0 < P.σ) (ms : MeasT Φ m) (hr : 0 < r)
    (p : Columns P Φ m C r t) (u : 200/r ≤ E) (v : C+16+20 ≤ E) :
    Checkers P Φ m E t := by
  intro i hi
  refine Budget.moment hσ (seen_ice _ _ _ i) ice_nn (by positivity : 0 < 200/r) ?_ u v
  let Y := fun (c : Hues i) h => r*((2:ℝ)^i)^2*tally (locks m (binsT m) i t c h)
  refine cover ms (hue_entropy hσ hi.le) (Y:=Y) (fun c => ?_) (fun c => ?_)
    (fun h => cheap_ice hr h _ _ _ _)
  · exact (seen_locks _ _ _ _ c).use (fun w => r*((2:ℝ)^i)^2*tally w)
  · exact prescribe ms (seen_locks _ _ _ _ c) (subset_entropy hσ hi.le c) (p i hi c)
end Net
end FH.DT
#print axioms FH.DT.Net.Columns.check

