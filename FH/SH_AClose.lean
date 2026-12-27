/-
  Bounded terminals cost at most K(1+|log δ|). Combining this bound
  with the dyadic induction proves Operation A with its original
  quantifiers and requires only the stated palette conditions.
-/
import FH.SH_AGrouped
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P₀ : Params} {c : DConst} {Pal : Palette} {R δ τ : ℝ}

def unitFee (τ : ℝ) (K n : ℕ) :=
  (((n+1) * K : ℕ) : ℝ) * (1 + |Real.log (τ / 2 * ((1/(n+1:ℝ))/(K+1)))|)
def bulk (P₀ : Params) (c : DConst) := 2 * P₀.τ * |c.cμ| + 3
def terminalFee (P₀ : Params) (c : DConst) (R : ℝ) :=
  unitFee P₀.τ (pathLen R) (num R) + (|c.Mp| + bulk P₀ c) * (dim R:ℝ)^3

theorem charge_le (ht : 0 < τ) (hd : 0 < δ) (K n : ℕ) :
    T8.charge τ (stepGap δ n) K n ≤ unitFee τ K n * timeFactor δ := by
  let b := τ / 2 * ((1/(n+1:ℝ))/(K+1))
  have hb : 0 < b := by unfold b; positivity
  have he : τ / 2 * (stepGap δ n / (K+1)) = b * δ := by unfold b stepGap; ring
  rw [T8.charge,unitFee,he, Real.log_mul hb.ne' hd.ne',mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
  change |Real.log b| + |Real.log δ| ≤ (1 + |Real.log b|) * (1 + |Real.log δ|)
  linarith only [mul_nonneg (abs_nonneg (Real.log b)) (abs_nonneg (Real.log δ))]

theorem bulk_pos (P₀ : Params) (c : DConst) : 0 < bulk P₀ c := by
  have := P₀.hτ
  unfold bulk
  positivity
theorem fee_nn (P₀ : Params) (c : DConst) (R : ℝ) : 0 ≤ terminalFee P₀ c R := by
  have := bulk_pos P₀ c
  unfold terminalFee unitFee
  positivity

theorem short (P₀ : Params) (c : DConst) (Pal : Palette) (R : ℝ) :
    Short P₀ c Pal R (terminalFee P₀ c R) := by
  intro S hS hE Q lam a δ M H i W r I u n hs e _
  obtain ⟨hr,hk,hn,ht,hv⟩ := H.limited n hs
  obtain ⟨G,hg,hg'⟩ := H.grouped n hn
  have hlow := T8.grouped (P := S.P) hr (H.mass n) hk hg (stepGap_pos H.hδ _) hg'
    (T8.potential hS.pot hE ht e)
  refine le_trans ?_ hlow
  rw [EReal.coe_le_coe_iff, hS.same.τ]
  have v0 : 0 ≤ W.vol := by unfold Box.vol; have := W.hlen; positivity
  have m : |S.P.μ| ≤ |c.cμ| :=
    hS.mu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hS.eps).trans
      (mul_le_of_le_one_right (abs_nonneg _) hS.pot.small))
  have hp := P₀.hτ
  have hb : S.P.p * W.vol + (P₀.τ * |S.P.μ| * (2 * W.vol) + 3 * W.vol) ≤
      (|c.Mp| + bulk P₀ c) * (dim R:ℝ)^3 * timeFactor δ := by
    have h1 : S.P.p ≤ |c.Mp| := (le_abs_self _).trans (hS.pr.trans (le_abs_self _))
    have h2 : S.P.p + 2 * P₀.τ * |S.P.μ| + 3 ≤ |c.Mp| + bulk P₀ c := by
      unfold bulk
      linarith only [h1,mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * P₀.τ by positivity)]
    have h3 := bulk_pos P₀ c
    have h4 := mul_le_mul h2 hv v0 (by positivity)
    have h5 := h4.trans (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ timeFactor δ from le_add_of_nonneg_right (abs_nonneg _)))
    linarith only [h5]
  rw [terminalFee,add_mul]
  linarith only [hb,charge_le hp H.hδ (pathLen R) (num R)]

end FH.QG.SH.A

namespace FH.QG.SH
open FH FH.QG.SH.A
theorem op_a {P₀ : Params} {c : DConst} {Pal : Palette}
    (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N) :
    OpA_19Q P₀ c Pal :=
  op_a_of_short hfit hnum fun k _ R _ => ⟨_, fee_nn P₀ (c.kk k) R, short P₀ _ Pal R⟩

#print axioms A.short
#print axioms op_a
end FH.QG.SH
