/-
Only the spatial seam pays the full activity. The remainder pays O(1/m) per site-time cell.
-/
import FH.DT_CellTail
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

def expense (P : Params) (m : ℕ) (z : CellT) : ℝ :=
  2/(m:ℝ) + if seam m z then 1 + price P m else 0

theorem cell_exp (h : Rates P m) (hm : 0 < m) (z : CellT) :
    oneCell P m (prize P m) z + 1 ≤ er (Real.exp (expense P m z)) := by
  refine (add_le_add (cell_upper h hm z) le_rfl).trans ?_
  have y := price_pos P m
  have t : 0 ≤ 2/(m:ℝ) := by positivity
  have e := Real.add_one_le_exp (2/(m:ℝ))
  unfold expense
  by_cases u : seam m z
  · rw [ind_t u,one_mul,if_pos u,← ENNReal.ofReal_add t (Real.exp_pos _).le,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have b := Real.one_le_exp y.le
    have c := mul_le_mul e (mul_le_mul_of_nonneg_right a (Real.exp_pos (price P m)).le)
      (by positivity) (Real.exp_pos _).le
    rw [Real.exp_add,Real.exp_add]
    linarith [mul_nonneg t (sub_nonneg.2 b)]
  · rw [ind_f u,zero_mul,add_zero,if_neg u,add_zero,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add t zero_le_one]
    exact ENNReal.ofReal_le_ofReal e

theorem cards (m : ℕ) : ((cells m).card : ℝ) = (m:ℝ)^3 ∧
    (((cells m).filter (seam m)).card : ℝ) ≤ 4 * (m:ℝ)^2 := by
  constructor
  · simp [cells,FHG.tbox,Box.sites]; ring
  · have h : (cells m).filter (seam m) ⊆ BR.ring (FHG.tbox m m) ×ˢ Finset.range m :=
      fun z hz => Finset.mem_product.2 ⟨(Finset.mem_filter.1 hz).2,
        (Finset.mem_product.1 (Finset.mem_filter.1 hz).1).2⟩
    have b := Finset.card_le_card h
    rw [Finset.card_product,Finset.card_range] at b
    have u : (BR.ring (FHG.tbox m m)).card ≤ 2*(m+m) := BR.ring_card _
    have p := b.trans (Nat.mul_le_mul_right _ u)
    exact_mod_cast p.trans_eq (show 2*(m+m)*m = 4*m^2 by ring)

theorem expenses (h : Rates P m) (hm : 0 < m) (hs : 0 < P.σ) :
    ∑ z ∈ cells m, expense P m z ≤ 10 * (m:ℝ)^(2+P.σ) := by
  have p := price_pos P m
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have o := Real.one_le_rpow m1 hs.le
  have h1 : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold expense
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,(cards m).1,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Real.rpow_add h1,
    Real.rpow_two,show (m:ℝ)^3 * (2/(m:ℝ)) = 2*(m:ℝ)^2 by field_simp]
  have v := mul_le_mul (cards m).2 (show 1+price P m ≤ 2*(m:ℝ)^P.σ by linarith [h.cap])
    (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left o (sq_nonneg (m:ℝ))]

theorem gen_bound (h : Rates P m) (hm : 0 < m) (hs : 0 < P.σ) :
    gen P m ≤ er (Real.exp (10 * (m:ℝ)^(2+P.σ))) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (expenses h hm hs)))
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_le_prod' fun z _ => cell_exp h hm z

theorem bd_le (hm : 0 < m) (he : P.ε₀ ≤ 1) : bd P m ≤ 100 * (m:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have u : (FHG.tbox m m).len = m := by simp [FHG.tbox,hm]
  have v := BR.bdC_card (Q := FHG.tbox m m) (by rwa [u])
  rw [B.bArea,u] at v
  dsimp only [FHG.tbox] at v
  unfold bd
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  dsimp only [FHG.tbox]
  nlinarith
end Charge
end FH.DT
#print axioms FH.DT.Charge.gen_bound
#print axioms FH.DT.Charge.bd_le
