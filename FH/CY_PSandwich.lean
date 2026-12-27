/-
A pointwise sandwich at fixed event list, summed before applying logarithms. No exchange of a sum with a lower integral is needed.
-/
import FH.CY_PSlice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}
open FH.RiskC
variable {P : Params} {Φ Ψ Υ : FHG.MPot} {ε δ E r : ℝ} {z : Fin 3 → ℝ}

theorem Per.left (k : Per d J ε δ Φ Ψ) (g0 : 0 ≤ g) :
    FHG.Zper P 0 (FHG.Fld.of z) Ψ d J ≤
      FHG.er (Real.exp (tvol d J*δ)) * FHG.Zper P g (FHG.Fld.of z) Φ d J := by
  obtain ⟨_,u⟩ := perW_refl (d:=d) (by linarith [k.hd]) true
  refine z_bound fun w n ev => ?_
  by_cases h : countP ev = 0
  · rw [slice_same (g:=g) h]
    exact k.symm.same (u w).2 g0 h
  rw [slice_erase h]
  exact zero_le _

theorem Per.item (k : Per d J ε δ Φ Ψ) (p : Per d J ε δ Υ Ψ)
    (u : ∀ x, w (redT d x) = w x) (g0 : 0 ≤ g) :
    3 * sliceT P g z Φ d J w ev ≤
      (2 * FHG.er (Real.exp (2 * (tvol d J*δ)))) * sliceT P (2*g) z Υ d J w ev +
      FHG.er (Real.exp (tvol d J*δ)) * sliceT P 0 z Ψ d J w ev := by
  have v := (k.double p).more (P:=P) (z:=z) (ev:=ev) u g0
  rw [mul_add,←two_mul] at v
  rw [mul_assoc]
  by_cases h : countP ev = 0
  · rw [bonus,if_pos h,show FHG.er 1 = 1 from ENNReal.ofReal_one,one_mul] at v
    rw [slice_same (g:=g) h]
    have a := k.same (P:=P) (z:=z) u g0 h
    exact (le_of_eq (show 3 * sliceT P g z Φ d J w ev =
      2 * sliceT P g z Φ d J w ev + sliceT P g z Φ d J w ev by ring)).trans
        (add_le_add (mul_le_mul_of_nonneg_left v (zero_le _)) a)
  rw [bonus,if_neg h] at v
  have b : 2 * FHG.er (3/2) = 3 := by
    unfold FHG.er
    rw [←show ENNReal.ofReal 2 = 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [←b,mul_assoc]
  exact (mul_le_mul_of_nonneg_left v (zero_le _)).trans (le_add_right le_rfl)

theorem Per.right (k : Per d J ε δ Φ Ψ) (p : Per d J ε δ Υ Ψ) (g0 : 0 ≤ g) :
    3 * FHG.Zper P g (FHG.Fld.of z) Φ d J ≤
      (2 * FHG.er (Real.exp (2 * (tvol d J*δ)))) * FHG.Zper P (2*g) (FHG.Fld.of z) Υ d J +
      FHG.er (Real.exp (tvol d J*δ)) * FHG.Zper P 0 (FHG.Fld.of z) Ψ d J := by
  obtain ⟨_,u⟩ := perW_refl (d:=d) (by linarith [k.hd]) true
  rw [slices,slices,slices,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun _ => k.item p (u w).2 g0

#print axioms Per.right
end FH.CY
