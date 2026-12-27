/-
K9_Parts. Sums over bins and signs grouped by the unit cells of the bin and of
the density times: one event cell (`grp1`), one or two density cells (`grp2`, `grp3`).
-/
import FH.K9_Clamp
import FH.K9_Coef
import FH.K8_Item10

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz KK two DenLoc cl cl_units)
open FH.Q84.Need (cutO cutV)
open FH.K8 (dc dc_mem)

/-! ### grouping by cells -/
section grp
variable {A C K X : Type} [Fintype A] [Fintype C] [Fintype K] [Fintype X] [DecidableEq C]
theorem grp1 (κ : K → C) (g : Bool → Bool → K → A → ℂ) :
    ∑ z : A × C, avB (fun s s' => ∑ k, if κ k = z.2 then g s s' k z.1 else 0) = avB fun s s' => ∑ e, ∑ k, g s s' k e := by
  rw [← avB_sum]; congr 1; funext s s'
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp
theorem grp2 (κ : K → C) (lam : Bool → Bool → K → C) (h : A → X → ℂ) (g : Bool → Bool → K → A → X → ℂ) :
    ∑ z : A × C, ∑ x : X × C, h z.1 x.1 * avB (fun s s' => ∑ k, if κ k = z.2 ∧ lam s s' k = x.2 then g s s' k z.1 x.1 else 0) =
      avB fun s s' => ∑ e, ∑ k, ∑ x, h e x * g s s' k e x := by
  simp only [FH.K8.mul_avB]
  simp only [← avB_sum]; congr 1; funext s s'
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have : ∀ (y : C) (x : X) (y' : C) (k : K), h e x * (if κ k = y ∧ lam s s' k = y' then g s s' k e x else 0) =
      if κ k = y then (if lam s s' k = y' then h e x * g s s' k e x else 0) else 0 := fun y x y' k => by
    by_cases h1 : κ k = y <;> by_cases h2 : lam s s' k = y' <;> simp [h1, h2]
  simp only [this]
  calc _ = ∑ y : C, ∑ x : X, ∑ k : K, ∑ y' : C, if κ k = y then (if lam s s' k = y' then h e x * g s s' k e x else 0) else 0 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y : C, ∑ x : X, ∑ k : K, if κ k = y then h e x * g s s' k e x else 0 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    _ = ∑ y : C, ∑ k : K, ∑ x : X, if κ k = y then h e x * g s s' k e x else 0 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ k : K, ∑ y : C, ∑ x : X, if κ k = y then h e x * g s s' k e x else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by simp
theorem grp3 (κ : K → C) (lam lam' : Bool → Bool → K → C) (h : A → X → ℂ) (g : Bool → Bool → K → A → X → X → ℂ) :
    ∑ z : A × C, ∑ x : X × C, ∑ y : X × C, h z.1 x.1 * (h z.1 y.1 *
      avB (fun s s' => ∑ k, if κ k = z.2 ∧ lam s s' k = x.2 ∧ lam' s s' k = y.2 then g s s' k z.1 x.1 y.1 else 0)) =
      avB fun s s' => ∑ e, ∑ k, ∑ x, ∑ y, h e x * (h e y * g s s' k e x y) := by
  have e2 : avB (fun s s' => ∑ e, ∑ k, ∑ x, ∑ y, h e x * (h e y * g s s' k e x y)) =
      avB fun s s' => ∑ e, ∑ k, ∑ x : X × X, h e x.1 * h e x.2 * g s s' k e x.1 x.2 := by
    congr 1; funext s s'
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e2]
  simp only [FH.K8.mul_avB]
  simp only [← avB_sum]; congr 1; funext s s'
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.mul_sum]
  calc _ = ∑ q : C, ∑ k : K, ∑ x : X × C, ∑ y : X × C, h e x.1 * (h e y.1 *
        if κ k = q ∧ lam s s' k = x.2 ∧ lam' s s' k = y.2 then g s s' k e x.1 y.1 else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ => ?_)
        exact Finset.sum_comm
    _ = ∑ k : K, ∑ q : C, ∑ x : X × C, ∑ y : X × C, h e x.1 * (h e y.1 *
        if κ k = q ∧ lam s s' k = x.2 ∧ lam' s s' k = y.2 then g s s' k e x.1 y.1 else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by
        simp only [Fintype.sum_prod_type, ite_and]
        rw [Finset.sum_eq_single (κ k) (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (lam s s' k) (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (lam' s s' k) (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
        simp; ring
end grp
end FH.K9
