/-
Pointwise conversion of a defect cost to a larger pin rate, without touching the field.
-/
import FH.C13_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FHG FH.RiskC
variable {L Ml : List Ev}

open FH.R4
variable {P : Params} {r g h : ℝ} {β : Fin 3 → ℝ}

theorem active (P : Params) (r0 : 0 ≤ r) (h : r * Real.exp 1 ≤ g)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (∏ i, amplitude P r (ev i)) * Real.exp (FHG.nPins ⟨n,ts,ev⟩) ≤ ∏ i, amplitude P g (ev i) := by
  have p : (FHG.nPins ⟨n,ts,ev⟩:ℝ) = ∑ i, if (ev i).isPin = true then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one];rfl
  rw [p,Real.exp_sum,← Finset.prod_mul_distrib]
  have := P.hτ
  refine Finset.prod_le_prod ?_ ?_
  · intro i _
    apply mul_nonneg _ (Real.exp_pos _).le
    cases ev i <;> simp only [amplitude] <;> positivity
  intro i _
  cases ev i
  · simp [amplitude,FreeEvent.isPin]
  simp only [amplitude,FreeEvent.isPin,if_true]
  calc _ = Real.sqrt 2 * (r * Real.exp 1) * P.τ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) this.le

theorem paid (P : Params) (r0 : 0 ≤ r) (h : r * Real.exp 1 ≤ g)
    (bias E W C : ℝ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (he : E-W ≤ (FHG.nPins ⟨n,ts,ev⟩:ℝ)+C) :
    FHG.er ((∏ i, amplitude P r (ev i)) * Real.exp (bias+E)) ≤
      FHG.er (Real.exp C) * FHG.er ((∏ i, amplitude P g (ev i)) * Real.exp (bias+W)) := by
  have a0 : 0 ≤ ∏ i, amplitude P r (ev i) := by
    refine Finset.prod_nonneg fun i _ => ?_
    have := P.hτ
    cases ev i <;> simp only [amplitude] <;> positivity
  unfold FHG.er
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (∏ i, amplitude P r (ev i)) * Real.exp (FHG.nPins ⟨n,ts,ev⟩ + (C + (bias+W))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) a0
       _ = (∏ i, amplitude P r (ev i)) * Real.exp (FHG.nPins ⟨n,ts,ev⟩) * Real.exp (C+(bias+W)) := by rw [Real.exp_add, mul_assoc]
       _ ≤ (∏ i, amplitude P g (ev i)) * Real.exp (C + (bias+W)) :=
        mul_le_mul_of_nonneg_right (active P r0 h ts ev) (Real.exp_pos _).le
       _ = _ := by rw [Real.exp_add];ring

#print axioms paid
end FH.C13
