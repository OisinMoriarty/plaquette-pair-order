/-
FH.W8_Pad. Extend a history by no moves on the two end
segments. Only a surface cost is incurred in the kernel.
-/
import FH.W8_Pot
import FH.W8_Occ
import FH.HX_WP
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.W8
open FH FH.HX.Sh
variable {R W : Box} {P : Params} {Φ : MPot}

def fee (P : Params) (R : Box) : ℝ := (8 * |P.τ*P.μ| + 6) * R.sites.card

lemma exponent (h : Thin R W) (hp : PotOkM P.ε₀ Φ) (w : Word) (l : List Timed) :
    -(fee P R) + (P.τ * P.μ * occupation R w l + PhiOnM Φ R .open_ [] ⟨w,l⟩) ≤
      P.τ * P.μ * occupation W w l + PhiOnM Φ W .open_ [] ⟨w,l⟩ := by
  have u := mul_le_mul_of_nonneg_left (occ h w l) (abs_nonneg (P.τ*P.μ))
  rw [← abs_mul, abs_le] at u
  have d := (abs_le.mp (pot h hp ⟨w,l⟩)).1
  unfold fee
  linarith

lemma pointwise (h : Thin R W) (hp : PotOkM P.ε₀ Φ) (w : Word)
    {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    ENNReal.ofReal (Real.exp (-(fee P R))) *
      weight P 0 0 (PhiOnM Φ R .open_ []) R w w [] ts ev ≤
      weight P 0 0 (PhiOnM Φ W .open_ []) W w w [] ts ev := by
  have nn : 0 ≤ ∏ i, amplitude P 0 (ev i) := by
    refine Finset.prod_nonneg fun i _ => ?_
    have := P.hτ
    cases ev i <;> simp only [amplitude] <;> positivity
  unfold weight
  simp only [← h.sites,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  split
  · rename_i good
    rw [if_pos (by simpa only [← h.sites] using good),← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (exponent h hp w _)) nn)
  · simp

theorem pad (h : Thin R W) (hp : PotOkM P.ε₀ Φ) (w : Word) {x : ℝ}
    (hl : lower x (Zo P 0 0 Φ .open_ R (bare w w))) :
    lower (x - fee P R) (Zo P 0 0 Φ .open_ W (bare w w)) := by
  have s : ∀ n, simplex R n ⊆ simplex W n :=
    fun _ _ ht => ⟨ht.1, fun i => ⟨lt_of_le_of_lt h.lo (ht.2 i).1,(ht.2 i).2.trans_le h.hi⟩⟩
  apply lower_of
  rw [sub_eq_neg_add,Real.exp_add,ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_left' (of_lower hl) _).trans ?_
  simp only [Zo,ZoF,kernelF,bare,Record.timed,List.map_nil,mul_one]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono' (Measure.restrict_mono (s n) le_rfl) (fun ts => pointwise h hp w ts ev)

#print axioms pad
end FH.W8
