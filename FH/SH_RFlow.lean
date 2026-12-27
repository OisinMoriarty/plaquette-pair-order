/-
  At a child touching all raw faces there is no inherited normal
  standard face. A correction in a tangential direction uses only
  the unit rounding allowance. A child losing a raw face may use
  the full twelve-edge estimate.
-/
import FH.SH_RLocal
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {e : ℝ} {w : E12 → ℝ}

open Finset
variable (ctl : A.Control P W r I u x) (corr : Correction P W r I e)
include ctl corr

theorem residual_bound {m : ℝ} (hm : 0 ≤ m)
    (hu : ∀ f, tch v f → f ∉ I → |u f| ≤ m) :
    |(dem W r v : ℝ) - out (A.bias P W) v| ≤ 3 * ((m + 4 * e) * (W.s/2)^2) := by
  refine A.residual ctl.big ctl.rg fun f ht => ?_
  by_cases hf : f ∈ I
  · exact (corr.raw v f ht hf).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hm,corr.nn]) (sq_nonneg _))
  have he := mul_le_mul_of_nonneg_right (hu f ht hf) (sq_nonneg (W.s/2))
  linarith only [he,corr.one,ctl.std v f ht hf]

variable (wire : Wiring P W r I w)
include wire

theorem rough (v : V8) :
    peak (A.junior I v) (A.anchorsFor u w v) ≤ 24 * peak I u + 97 * e := by
  obtain ⟨g,hg,f,hc,hm⟩ := wire
  have hp := peak_nn I u
  have h0 := corr.nn
  have ht : 0 < (W.s / 2)^2 := by have := ctl.pos; positivity
  have h1 := sum_le_sum fun v (_ : v ∈ (univ : Finset V8)) =>
    residual_bound (v := v) ctl corr hp (fun _ _ hf => le_peak u hf)
  rw [sum_const,card_univ,show Fintype.card V8 = 8 by decide,nsmul_eq_mul] at h1
  push_cast at h1
  refine peak_le (by positivity) fun a ha => ?_
  rw [A.anchorsFor]
  split
  next htch =>
    have hn : a ∉ I := fun h => ha (A.mem_junior.2 ⟨h,htch⟩)
    linarith only [hp,h0,le_peak u hn]
  rw [A.abs_internal,hm,div_le_iff₀ ht]
  refine (hc.gross _).trans ?_
  linarith only [corr.one,h1]

theorem tight (he : A.junior I v = I) :
    peak I (A.anchorsFor u w v) ≤ 3 * tan I u + 13 * e ∧
      tan I (A.anchorsFor u w v) ≤ max (tan I u) e := by
  obtain ⟨g,hg,f,hc,hm⟩ := wire
  have hp := tan_nn I u
  have h0 := corr.nn
  have ht : 0 < (W.s/2)^2 := by have := ctl.pos; positivity
  have hv := A.lit he hg
  have hn (a) (ha : tch v a) (hi : a ∉ I) : |u a| ≤ tan I u :=
    le_tan u hi fun h => A.opp_dark ha (A.lit he h)
  have hr := residual_bound ctl corr hp hn
  refine ⟨peak_le (by positivity) fun a ha => ?_,tan_le (h0.trans (le_max_right _ _)) fun a ha ho => ?_⟩
  · rw [A.anchorsFor]
    split
    next hat => linarith only [hp,h0,hn a hat ha]
    rw [A.abs_internal,hm,div_le_iff₀ ht]
    have hs := hc.inner v hv (B.axis a)
    dsimp only at hs
    split at hs
    · linarith only [corr.one,hr,hs]
    · linarith only [corr.one,mul_nonneg hp ht.le,hs]
  · rw [A.anchorsFor]
    split
    next hat => exact (hn a hat ha).trans (le_max_left _ _)
    next hat =>
      refine le_trans ?_ (le_max_right _ _)
      rw [A.abs_internal,hm,div_le_iff₀ ht]
      have hs := hc.inner v hv (B.axis a)
      dsimp only at hs
      have hne : B.axis a ≠ B.axis g := fun h => ho ((A.opp_of_axis hat hv h).symm ▸ hg)
      rw [if_neg hne,add_zero] at hs
      exact hs.trans corr.one

#print axioms rough
#print axioms tight
end FH.QG.SH.R
