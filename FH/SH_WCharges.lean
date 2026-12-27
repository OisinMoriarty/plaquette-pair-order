/-
  Numeric costs for advancing one level at a charged cell, for stopping at the minimum width, and for the initial cut.
-/
import FH.SH_WProfile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {σ V A C D₀ : ℝ} {P : Params}

theorem toll_le (P : Params) (Q : Box) (hs : 0 ≤ σ) (n : ℕ) :
    toll P * (Q.vol / (mesh n:ℝ)) ≤ toll P * (scale σ n * Q.vol) := by
  refine mul_le_mul_of_nonneg_left ?_ (toll_nn _)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (scale_pos hs n) (volume_nn Q)

theorem Profile.stop (f : Profile P F σ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hD : 0 ≤ D₀)
    (hc : 256*D₀ ≤ C) (hs : 0 ≤ σ) (hd : scale σ 0 * Q.vol ≤ f.d 0 Q) :
    (P.p + D₀) * Q.vol ≤ f.expense A B C 0 Q := by
  have e : 256 * scale σ 0 * Q.vol ≥ Q.vol := by
    have h := scale_pos hs 0
    norm_num [mesh,b₀] at h
    linarith only [mul_le_mul_of_nonneg_right h (volume_nn Q)]
  have hd' : 0 ≤ scale σ 0 * Q.vol := mul_nonneg (scale_nn _ _) (volume_nn _)
  have h1 := mul_le_mul hc hd hd' (show 0 ≤ C by linarith)
  unfold expense
  rw [f.total_zero]
  linarith only [h1,mul_le_mul_of_nonneg_left e hD,mul_nonneg ha (f.enn Q),mul_nonneg hb hd']

theorem Profile.advance (f : Profile P F σ) (hs : 0 ≤ σ) (hb : 0 ≤ B)
    (hc : 2*(toll P+B) ≤ C) (hd : scale σ (n+1) * Q.vol ≤ f.d (n+1) Q) :
    toll P * (Q.vol/(mesh n:ℝ)) + f.expense A B C n Q ≤ f.expense A B C (n+1) Q := by
  have h1 := toll_le P Q hs n
  have h2 := mul_le_mul_of_nonneg_right (scale_step hs n) (volume_nn Q)
  have h3 := mul_nonneg (scale_nn σ (n+1)) (volume_nn Q)
  have h4 := add_nonneg (toll_nn P) hb
  have h5 := mul_le_mul hc hd h3 (show 0 ≤ C by linarith)
  unfold expense
  rw [f.total_succ]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 h4,h5,mul_nonneg hb h3]

theorem Profile.initial (f : Profile P F σ) (hs : 0 ≤ σ) (Q : Box) (n : ℕ) :
    toll P * (Q.vol/(mesh n:ℝ)) + f.expense A B C n Q ≤ f.expense A (toll P + B) C n Q := by
  unfold expense
  linarith only [toll_le P Q hs n]

theorem Profile.fixed (f : Profile P F σ) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (he : n3 b^2 * Q.vol ≤ f.e Q) :
    dens (main P A b) B σ (mesh n) * Q.vol ≤ f.expense A B C n Q := by
  unfold expense dens main scale
  rw [show FHG.n3 b = n3 b by rfl]
  linarith only [mul_le_mul_of_nonneg_left he ha,mul_nonneg hc (f.total_nn n Q)]

#print axioms Profile.advance
#print axioms Profile.stop
end FH.QG.SH.MF
