/-
FH.S8_MWeight. Restore the exterior markers in the full history
weight and then in the ordered integrals.
-/
import FH.S8_Markers
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.HX.Sh
variable {Q : Box} {P : Params} {Φ : MPot} {lam : Record} {e : ExtM} {g s x : ℝ}

theorem open_eq (P : Params) (Φ : MPot) (Q : Box) (g : ℝ) (lam : Record) :
    Zo P g 0 Φ .open_ Q lam = Zg (state P Φ) g .open_ Q lam := by
  simp only [Zo,ZoF,kernelF,Zg,Zcirc,kernel,mul_one]
  rfl

theorem mark_weight (hp : FH.U.PotOkM P.ε₀ Φ) (he : FH.U.ExtOk e Q lam)
    (size : Sized s Q) (hg : 0 ≤ g) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    ENNReal.ofReal (Real.exp (-(144*s^2))) *
      weight P g 0 (PhiOn (state P Φ).Φ Q (erase e)) Q lam.wlo lam.whi lam.timed ts ev ≤
      weight P g 0 (PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ts ev := by
  have nn : 0 ≤ ∏ i, amplitude P g (ev i) := by
    refine Finset.prod_nonneg fun i _ => ?_
    have := P.hτ
    cases ev i <;> simp only [amplitude] <;> positivity
  unfold weight
  dsimp only
  split
  · rw [← ENNReal.ofReal_mul (by positivity),mul_left_comm,← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) nn)
    have a := (abs_le.mp (markers hp he size ⟨lam.wlo,allActs lam.timed ts ev⟩)).2
    linarith
  · simp

theorem restore (hp : FH.U.PotOkM P.ε₀ Φ) (he : FH.U.ExtOk e Q lam)
    (size : Sized s Q) (hg : 0 ≤ g)
    (hl : lower x (Zg (state P Φ) g (erase e) Q lam)) :
    lower (x - 144*s^2) (Zo P g 0 Φ e Q lam) := by
  apply lower_of
  rw [sub_eq_neg_add,Real.exp_add,ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_left' (of_lower hl) _).trans ?_
  simp only [Zo,ZoF,kernelF,Zg,Zcirc,kernel,mul_one]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ts => mark_weight hp he size hg ts ev

#print axioms restore
end FH.S8
