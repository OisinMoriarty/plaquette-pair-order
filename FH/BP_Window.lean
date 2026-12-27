/-
FH.BP_Window. The domination estimate at all densities in the window of B.13.
-/
import FH.BP_Blank
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.BR FH.B FH.Fin

structure Window (M : ℝ) (P : Params) : Prop where
  nn : 0 ≤ P.ε₀
  le : P.ε₀ ≤ 1
  slope : |P.μ| ≤ M * P.ε₀
  density : |P.ν - 1| ^ 2 ≤ M * P.ε₀

theorem Window.νbd {M : ℝ} {P : Params} (h : Window M P) : |P.ν| ≤ 2 + |M| := by
  have e : M * P.ε₀ ≤ |M| := (mul_le_mul_of_nonneg_right (le_abs_self _) h.nn).trans
    (mul_le_of_le_one_right (abs_nonneg _) h.le)
  have k := h.density.trans e
  rw [sq_abs] at k
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (P.ν-1-1/2),sq_nonneg (P.ν-1+1/2)]

def massC (τ M : ℝ) : ℝ := 2*τ*|M| + 7 + |M|

theorem weight_le {P : Params} {Cμ : ℝ} (hS : Window Cμ P) {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} (hb : FH.n3 b ≤ 1) {Ψ : History → ℝ}
    {Q : Box} (hΨ : ∀ h, |Ψ h| ≤ P.ε₀ * (3 * Q.vol)) (w w' : Word) (pres : List Timed) {n : ℕ}
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w w' pres ts ev ≤ er (g ^ nPin ev) * er (∏ i, okRate P b Q (ev i)) * er (Real.exp (massC P.τ Cμ * Q.vol)) := by
  by_cases hw : weight P g b Ψ Q w w' pres ts ev = 0
  · rw [hw]; exact zero_le _
  have hok := (weight_ne hw).1
  have ν := hS.νbd
  obtain ⟨e0,e1,hμ,-⟩ := hS
  have t := P.hτ
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  unfold weight
  simp only
  split
  swap
  · exact zero_le _
  set l := allActs pres ts ev
  set occ := occupation Q w l
  have ho := abs_le.1 (occ_bounds Q w l)
  have hφ := (abs_le.1 (hΨ ⟨w, l⟩)).2
  have key : P.τ * P.μ * occ + ∑ i, b i * current P Q ev occ i + Ψ ⟨w, l⟩ ≤ ∑ i, mvE b (ev i) + massC P.τ Cμ * Q.vol := by
    have a1 : P.τ * P.μ * occ ≤ 2 * P.τ * |Cμ| * Q.vol := by
      have h1 : |P.μ * occ| ≤ |Cμ| * (2 * Q.vol) := by
        rw [abs_mul]
        have : |P.μ| ≤ |Cμ| := hμ.trans (by nlinarith [le_abs_self Cμ, abs_nonneg Cμ])
        exact mul_le_mul this (occ_bounds Q w l) (abs_nonneg _) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) t.le
      nlinarith
    have a2 : ∑ i, b i * current P Q ev occ i = ∑ i, mvE b (ev i) + b 2 * (occ - P.ν * Q.vol) := by
      simp only [Fin.sum_univ_three, current, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases ev i with
      | pin => simp [mvE]
      | move x h => cases h <;> simp [mvE]
    have a3 : b 2 * (occ - P.ν * Q.vol) ≤ (4 + |Cμ|) * Q.vol := by
      have h1 : |occ - P.ν * Q.vol| ≤ (4 + |Cμ|) * Q.vol := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_of_nonneg v0]
        linarith only [mul_le_mul_of_nonneg_right ν v0,occ_bounds Q w l]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ 1 * |occ - P.ν * Q.vol| := mul_le_mul_of_nonneg_right ((abs_le_n3 b 2).trans hb) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    have a4 : P.ε₀ * (3 * Q.vol) ≤ 3 * Q.vol := by nlinarith
    unfold massC; rw [a2]; nlinarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => okRate_nonneg _ _ _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have amp0 : ∀ i, 0 ≤ amplitude P g (ev i) := fun i => by cases ev i <;> simp only [amplitude] <;> positivity
  calc _ ≤ (∏ i, amplitude P g (ev i)) * Real.exp (∑ i, mvE b (ev i) + massC P.τ Cμ * Q.vol) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (Finset.prod_nonneg fun i _ => amp0 i)
    _ = (∏ i, amplitude P g (ev i) * Real.exp (mvE b (ev i))) * Real.exp (massC P.τ Cμ * Q.vol) := by
        rw [Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]; ring
    _ ≤ (∏ i, g ^ (if (ev i).isPin then 1 else 0) * rate P b (ev i)) * Real.exp (massC P.τ Cμ * Q.vol) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => mul_nonneg (amp0 i) (Real.exp_pos _).le) fun i _ => amp_rate (hok i)) (Real.exp_pos _).le
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        · congr 1; unfold nPin; rw [Finset.card_filter]
        · exact Finset.prod_congr rfl fun i _ => by unfold okRate; rw [if_pos (hok i)]



#print axioms weight_le
end FH.BP
