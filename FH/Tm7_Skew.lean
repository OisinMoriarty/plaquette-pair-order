/-
FH.Tm7_Skew. Bound the skew factor from below for every legal event and hence for the full list.
-/
import FH.Tm7_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
theorem fields (h : y.nm ≤ 1/4) : n3 y.vec ≤ 1 ∧ |y.s| ≤ 1/4 := by
  have hv : n3 y.vec ≤ y.nm := by
    apply Real.sqrt_le_sqrt
    simp [FHG.Fld.vec,Fin.sum_univ_three,sq_nonneg]
  have hs : |y.s| ≤ y.nm := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg y.b1,sq_nonneg y.b2,sq_nonneg y.v]
  exact ⟨hv.trans (by linarith),hs.trans h⟩

theorem skew (h : |y.s| ≤ 1/4) (h0 : ∀ i, (ev i).ok Q.sites) (ts : Fin n → ℝ) :
    E (-(n:ℝ)) ≤ FHG.skewF y ⟨n,ts,ev⟩ := by
  suffices a : ∀ i, E (-1) ≤ er (1 + y.s * FHG.skw y.hor (ev i)) by
    have q := Finset.prod_le_prod' (s:=Finset.univ) (fun i _ => a i)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at q
    have d : E (-1) ^ n = E (-(n:ℝ)) := by
      unfold E
      rw [← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul,mul_neg_one]
    rwa [d] at q
  intro i
  have m : |FHG.skw y.hor (ev i)| ≤ 2 := by
    have f := h0 i
    cases e : ev i with
    | pin => simp [FHG.skw]
    | move x b a q v w =>
      rw [e] at f
      exact FHG.skw_le _ _ _ _ _ _ _ f.2.2
  have d : |y.s * FHG.skw y.hor (ev i)| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul h m (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_neg]
  have e : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  exact (inv_anti₀ (by norm_num) e).trans (by linarith [(abs_le.mp d).1])

#print axioms skew
end FH.Tm7
