/-
  A retained child can use 3/2 of the parent's energy density.
  Only four children can retain a given raw face. A strict exit
  uses at most 1/8 after weighting by the number of raw faces.
-/
import FH.SH_RFlow
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {e : ℝ} {w : E12 → ℝ}

open Finset
variable (ctl : A.Control P W r I u x) (corr : Correction P W r I e)
    (wire : Wiring P W r I w)
include ctl corr wire

theorem strict_energy (v : V8) :
    energy (A.junior I v) (A.anchorsFor u w v) ≤ 1250000 * energy I u + 10000000 * e^2 := by
  let I' := A.junior I v
  let u' := A.anchorsFor u w v
  have h1 := pow_le_pow_left₀ (peak_nn I' u') (rough ctl corr wire v) 2
  have h2 := pow_le_pow_left₀ (tan_nn I' u') (tan_peak I' u') 2
  change energy I' u' ≤ _
  unfold energy
  nlinarith only [h1,h2,sq_nonneg (24 * peak I u - 97 * e),sq_nonneg (peak I u),sq_nonneg (tan I u),
    sq_nonneg e]

theorem retained_energy (he : A.junior I v = I) :
    energy I (A.anchorsFor u w v) ≤ 3/2 * energy I u + 10000000 * e^2 := by
  obtain ⟨h1,h2⟩ := tight ctl corr wire he
  have h3 := pow_le_pow_left₀ (peak_nn I (A.anchorsFor u w v)) h1 2
  have h4 := pow_le_pow_left₀ (tan_nn I (A.anchorsFor u w v)) h2 2
  have h5 : max (tan I u) e ^ 2 ≤ tan I u ^ 2 + e^2 := by
    rcases le_total (tan I u) e with h|h
    · rw [max_eq_right h];linarith only [sq_nonneg (tan I u)]
    rw [max_eq_left h];linarith only [sq_nonneg e]
  unfold energy
  nlinarith only [h3,h4,h5,sq_nonneg (3 * tan I u - 13 * e),sq_nonneg (tan I u),
    sq_nonneg (peak I u),sq_nonneg e]

theorem weighted {g : Face} (hg : g ∈ I) (v : V8) :
    scale (A.junior I v) * energy (A.junior I v) (A.anchorsFor u w v) ≤
    scale I * energy I u / 8 + (if tch v g then 3/2 * (scale I * energy I u) else 0) +
      weight * e^2 := by
  have h0 := energy_nn I u
  have hs : 0 ≤ scale I := zero_le_one.trans (scale_one _)
  have hn := mul_nonneg hs h0
  unfold weight
  by_cases he : A.junior I v = I
  · have h1 := mul_le_mul_of_nonneg_left (retained_energy ctl corr wire he) hs
    have h2 := mul_le_mul_of_nonneg_right (scale_high I) (sq_nonneg e)
    rw [he,if_pos (A.lit he hg)]
    linarith only [h1,h2,hn]
  have h1 := mul_le_mul_of_nonneg_left (strict_energy ctl corr wire v)
    (zero_le_one.trans (scale_one (A.junior I v)))
  have h2 := mul_le_mul_of_nonneg_right (scale_high (A.junior I v)) (sq_nonneg e)
  have h3 := mul_le_mul_of_nonneg_right (scale_strict (A.junior_sub _ _) he) h0
  split <;> linarith only [h1,h2,h3,hn]

theorem energy_step (hi : I.Nonempty) :
    ∑ v, kinetic (ch W v).s (A.junior I v) (A.anchorsFor u w v) ≤ kinetic W.s I u +
      8 * weight * (e^2 * (W.s/2)^3) := by
  obtain ⟨g,hg⟩ := hi
  have hw := sum_le_sum fun v (_ : v ∈ (univ : Finset V8)) => weighted ctl corr wire hg v
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,sum_const,
    card_univ,show Fintype.card V8 = 8 by decide,A.four,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at hw
  push_cast at hw
  have h1 := mul_le_mul_of_nonneg_right hw (pow_nonneg (half_pos ctl.pos).le 3)
  have h2 := mul_nonneg (mul_nonneg (zero_le_one.trans (scale_one I)) (energy_nn I u))
    (pow_nonneg ctl.pos.le 3)
  simp only [kinetic,ch_s]
  rw [← sum_mul]
  linarith only [h1,h2]

#print axioms energy_step
end FH.QG.SH.R
