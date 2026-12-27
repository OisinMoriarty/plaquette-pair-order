/-
FH.Gc7_Rate. Exact change of pin rate before any truncation, with the slope factor unchanged.
-/
import FH.Gc7_Pins
import FH.Tm7_Item
import FH.Sc7_Item
import FH.RT_Skew
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def pins (ev : Fin n → FreeEvent) : ℝ := ((Finset.univ.filter fun i => (ev i).isPin).card:ℝ)
def bare (P : Params) (g : ℝ) (Q : Box) (w v : Word) (pres : List Timed)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) := weight P g 0 0 Q w v pres ts ev

theorem act (P : Params) (g t : ℝ) (ev : Fin n → FreeEvent) :
    ∏ i, amplitude P (g * Real.exp t) (ev i) =
      (∏ i, amplitude P g (ev i)) * Real.exp (t * pins ev) := by
  have a (i : Fin n) : amplitude P (g * Real.exp t) (ev i) =
      amplitude P g (ev i) * Real.exp (if (ev i).isPin then t else 0) := by
    cases ev i <;> simp [amplitude,FreeEvent.isPin]
    ring
  have e : t * pins ev = ∑ i, if (ev i).isPin then t else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,pins,mul_comm]
  simp_rw [a]
  rw [Finset.prod_mul_distrib,e,Real.exp_sum]

theorem rate (P : Params) (g t : ℝ) (b : Fin 3 → ℝ) (Ξ : History → ℝ)
    (Q : Box) (w v : Word) (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P (g * Real.exp t) b Ξ Q w v pres ts ev =
      weight P g b Ξ Q w v pres ts ev * E (t * pins ev) := by
  simp only [weight]
  split
  · rw [act,E,← ENNReal.ofReal_mul' (Real.exp_pos _).le]
    congr 1;ring
  rw [zero_mul]

theorem reference (P : Params) (g : ℝ) (Ξ : History → ℝ)
    (Q : Box) (w v : Word) (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P (g * Real.exp 1) 0 Ξ Q w v pres ts ev =
      bare P g Q w v pres ts ev * E (Ξ ⟨w,allActs pres ts ev⟩ + pins ev) := by
  rw [rate,RiskT.weight_fact,BP.E_add,one_mul]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,mul_assoc]
  rfl
#print axioms rate
#print axioms reference
end FH.Gc7
