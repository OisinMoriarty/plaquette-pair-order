/-
  End rearrangements cost O(s³), intermediate rearrangements O(s).
  A logarithmic surcharge is paid only for the gap immediately
  following the charged time.
-/
import FH.SH_RStop
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {C U : ℝ} {d : ℝ → ℝ} {z : V8 → Record}

open FH.R7

theorem expense_le {s D U n f k M t : ℝ}
    (hu : 0 ≤ U) (hn : 0 ≤ n) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : f ≤ 3000 * s^3) (hk : k ≤ 420 * s)
    (hs3 : s^3 ≤ M) (hnm : s*n ≤ 6*M) (hd : s ≤ 2*D) :
    2 * (f * (U + U)) + k * (n * (U + U) + t) ≤ 20000 * (U * M + 2 * D * t) := by
  have h1 := mul_le_mul_of_nonneg_right hf hu
  have h2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ n*(U + U) + t by positivity)
  have h3 := mul_le_mul_of_nonneg_right hs3 hu
  have h4 := mul_le_mul_of_nonneg_right hnm hu
  have h5 := mul_le_mul_of_nonneg_right hd ht
  have h6 := mul_nonneg hu ((pow_nonneg hs 3).trans hs3)
  have h7 := mul_nonneg hs ht
  linarith only [h1,h2,h3,h4,h5,h6,h7]

namespace Setup
variable (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
include H n

theorem moves : (first W : ℝ) ≤ 3000 * W.s ^ 3 ∧ (middle W : ℝ) ≤ 420 * W.s := by
  obtain ⟨-,-,hl,hm,-⟩ := H.dimensions n
  have h8 := H.size n
  have hs : 1 ≤ W.s := by linarith
  have h0 : 0 ≤ W.s := by linarith
  have hd : (diam W:ℝ) ≤ 4 * W.s := by unfold diam;push_cast;linarith
  have hc : (W.sites.card:ℝ) ≤ 4 * W.s^2 := by
    have he : W.sites.card = W.L1 * W.L2 := by simp [Box.sites]
    rw [he,Nat.cast_mul,show 4 * W.s^2 = 2 * W.s * (2 * W.s) by ring]
    gcongr
  have h1 : (W.sites.card:ℝ) * (144 * (diam W:ℝ) + 27) ≤ 4 * W.s^2 * (590 * W.s) :=
    mul_le_mul hc (by linarith) (by positivity) (by positivity)
  have h2 : W.s ≤ W.s^3 := le_self_pow₀ hs (by norm_num)
  unfold first middle FF KK
  push_cast
  constructor <;> linarith only [h1,h2,hd,h8]

theorem threshold {τ : ℝ} (hg : Lg τ (4 * P.σ) Q.s) :
    Real.log (max 1 (2 / τ)) + Real.log (first W + 1) ≤ Q.s ^ (4 * P.σ) := by
  have hQ : 1 ≤ Q.s := by linarith only [hg.s3]
  have hw : 0 ≤ W.s := by linarith [H.size n]
  have hw3 : W.s^3 ≤ Q.s^3 := by gcongr; exact n.root
  refine (add_le_add le_rfl (Real.log_le_log (by positivity) ?_)).trans hg.U
  linarith only [(H.moves n).1,hw3,one_le_pow₀ hQ (n:=3)]

theorem expense_bound (hi : I.Nonempty) (hs : ¬ cut P h W r I) (hc : 0 ≤ C) (hd : ∀ t, 0 ≤ d t) :
    expense W r (fee d I) (qAp P Q.s) (Q.s ^ (4 * P.σ)) ≤
      20000 * reserveT P h D C (Q.s ^ (4 * P.σ)) d W r I := by
  have h0 : 0 ≤ W.s := by linarith [H.size n]
  have hQ := h0.trans n.root
  have he : Real.log (1/qAp P Q.s) = Q.s ^ (4 * P.σ) := by
    rw [one_div,Real.log_inv,qAp,Real.log_exp,neg_neg]
  rw [expense,he]
  exact expense_le (by positivity) (by positivity) h0 (tally_nn hd _ _) (H.moves n).1 (H.moves n).2
    (H.cost_count n hi hs hc).1 (H.cost_count n hi hs hc).2 (H.stopped n hi hs).1

end Setup
#print axioms Setup.expense_bound
#print axioms Setup.threshold
end FH.QG.SH.R
