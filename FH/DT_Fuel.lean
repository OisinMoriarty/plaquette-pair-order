/-
An exponential moment of the number of moves pays for the discrepancy between slot averages and point samples on every scale.
-/
import FH.DT_Smooth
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

variable {K H ρ : ℝ}

def Fuel (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (H : ℝ) : Prop :=
  ZperF P Φ m 0 enumX ≤ er (Real.exp ((P.p+H)*(m:ℝ)^3))

theorem fee_one (hσ : 0 < P.σ) (i : ℕ) : 1 ≤ fee P m i :=
  le_trans (show (1:ℝ) ≤ m by exact_mod_cast NeZero.one_le (n:=m)) (fee_side hσ i)

theorem Budget.either {X Y Z : THist → ℝ} (hσ : 0 < P.σ) (ms : MeasT Φ m)
    (p : Budget P Φ m i C X) (q : Budget P Φ m i D Y)
    (me : HM fun h => er (Real.exp (X h))) (e : ∀ h, Z h ≤ X h ∨ Z h ≤ Y h) :
    Budget P Φ m i (max C D + 1) Z := by
  let f := fun Q : THist → ℝ => fun h => er (Real.exp (Q h))
  unfold Budget
  refine le_trans (b:=ZperF P Φ m 0 (fun h => f X h + f Y h)) (zf_mono ?_) ?_
  · intro h
    rcases e h with k|k
    · exact le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 k))
    · exact le_add_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 k))
  · have g := fee_one hσ (m:=m) i
    rw [zf_add ms me]
    refine Charge.exp_pair p q ?_ ?_
    · linarith [mul_le_mul_of_nonneg_right (le_max_left C D) (fee_pos hσ (m:=m) i).le]
    · linarith [mul_le_mul_of_nonneg_right (le_max_right C D) (fee_pos hσ (m:=m) i).le]

def countTax (i : ℕ) (h : THist) := (h.2.length:ℝ)/(2*(2:ℝ)^i)

theorem count_meas (i : ℕ) : HM (fun h => er (Real.exp (countTax i h))) := by
  intro w n ev
  simp only [countTax,tH,List.length_ofFn]
  exact measurable_const

theorem Fuel.discount (hσ : 0 < P.σ) (ms : MeasT Φ m) (hi : i ≤ Nat.log 2 m)
    (hH : 0 ≤ H) (a : Fuel P Φ m H) (p : Budget P Φ m i C (fun _ => 0)) :
    Budget P Φ m i (max (C+2*H) 0 +1) (countTax i) := by
  have u : Budget P Φ m i (C+2*H) (fun _ => 2*H*fee P m i+0) :=
    translate_exp p (le_of_eq (by ring))
  have v : Budget P Φ m i 0 (fun h => -(H*(m:ℝ)^3) + (h.2.length:ℝ)) :=
    translate_exp (X:=fun h => (h.2.length:ℝ)) a (le_of_eq (by ring))
  refine Budget.either hσ ms u v (fun _ _ _ => measurable_const) ?_
  intro h
  let x := (h.2.length:ℝ)
  rcases le_total x (2*H*(m:ℝ)^3) with k|k
  · left
    rw [countTax,div_le_iff₀ (by positivity)]
    have z := mul_le_mul_of_nonneg_left (fee_volume hσ hi) hH
    unfold x at k
    linarith
  · right
    have g : countTax i h ≤ x/2 := div_le_div_of_nonneg_left
      (by positivity) (by norm_num) (by linarith [size_one i])
    change countTax i h ≤ -(H*(m:ℝ)^3)+x
    linarith

def rich (C H r : ℝ) := max (max (C+2*H) 0 +1) (C+16*r+64+30) +1

theorem ContinuousBoxes.cost (hσ : 0 < P.σ) (ms : MeasT Φ m)
    (p : ContinuousBoxes P Φ m i C K t) (hr : 0 < r) (u : 2*r ≤ 1) (hk : 4*K*r ≤ 1)
    (hi : i ≤ Nat.log 2 m) (hH : 0 ≤ H) (a : Fuel P Φ m H) (q : Prism i) :
    Budget P Φ m i (rich C H r)
      (fun h => 2*(Net.cost P m (binsT m) t q h/(8000/r))) := by
  refine Budget.either hσ ms (a.discount hσ ms hi hH p.base)
    (p.budget hσ ms hr u hk hi q) (count_meas i) ?_
  intro h
  let y := avgCost P m (binsT m) t q h
  have u₀ : 0 ≤ countTax i h := by unfold countTax; positivity
  have z : Net.cost P m (binsT m) t q h ≤ 2*y + 512*countTax i h := by
    refine (correction _ _ _ _ _ _).trans_eq ?_
    unfold y avgCost countTax
    field_simp
    ring
  have b := mul_le_mul_of_nonneg_left z hr.le
  have g := mul_le_mul_of_nonneg_right u u₀
  rw [div_div_eq_mul_div]
  change _ ≤ _ ∨ _ ≤ r/1000*y
  by_cases e : countTax i h ≤ r/1000*y
  · right; linarith
  · left; linarith
end Net
end FH.DT
#print axioms FH.DT.Net.ContinuousBoxes.cost

