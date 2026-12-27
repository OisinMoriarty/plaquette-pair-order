/-
  Full terminal estimate, uniform in the exterior data. It needs
  no ratio, prior or pressure-identification hypothesis.
-/
import FH.SH_RExpense
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {C U : ℝ} {d : ℝ → ℝ} {z : V8 → Record}

open FH.R7
variable {P₀ : Params} {S : State}

def terminalK (P₀ : Params) (c : DConst) :=
  20000 + 2 * (2 * P₀.τ * |c.cμ| + 3 + |c.Mp|)

theorem terminalK_pos (P₀ : Params) (c : DConst) : 0 < terminalK P₀ c := by
  have := P₀.hτ
  unfold terminalK; positivity

theorem Setup.terminal (H : Setup Pal S.P c Q lam h δ x D)
    (n : Node Pal S.P c Q lam h x D W r I u)
    (hS : StateOk P₀ c S) (hi : I.Nonempty) (hs : ¬ cut S.P h W r I) (hc : 0 ≤ C)
    (hd : Charges (qAp S.P Q.s) lam.clock d) (hg : Lg P₀.τ (4 * S.P.σ) Q.s) (e : Ext) :
    lower (S.P.p * W.vol - terminalK P₀ c *
      reserveT S.P h D C (Q.s ^ (4 * S.P.σ)) d W r I) (Zfree S 0 e W r) := by
  have h0 : 0 ≤ W.s := by linarith [H.size n]
  have hQ := h0.trans n.root
  have q1 : qAp S.P Q.s ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.mpr (Real.rpow_nonneg hQ _))
  have ht := timing hd Setup.q0 q1 n.data.wf (n.full hi hs)
  have hu : 1 ≤ Q.s ^ (4 * S.P.σ) := by linarith only [hg.a,P₀.hτ]
  have low := terminal_kernel hS ht (H.stock n) (zero_le_one.trans hu) (H.threshold n hg) e
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) low
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans H.largeD
  have hτ := P₀.hτ
  have hk : 0 ≤ 2 * P₀.τ * |c.cμ| + 3 + |c.Mp| := by positivity
  have hm := mass_nn S.P h D hc h0 r I
  have hv := near_vol H.hd n.near n.size
  have hm2 : W.s^3 ≤ reserveT S.P h D C (Q.s ^ (4 * S.P.σ)) d W r I :=
    ((H.cost_count n hi hs hc).1.trans (le_mul_of_one_le_left hm hu)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (tally_nn hd.nn I r)))
  have hv2 := mul_le_mul_of_nonneg_left
    (show W.vol ≤ 2 * reserveT S.P h D C (Q.s ^ (4 * S.P.σ)) d W r I
      by linarith only [hv.2,hm2]) hk
  have hp := mul_le_mul_of_nonneg_right
    (((le_abs_self S.P.p).trans hS.pr).trans (le_abs_self _)) hv.1
  unfold terminalK
  linarith only [hv2,hp,H.expense_bound n hi hs hc hd.nn]

#print axioms Setup.terminal
end FH.QG.SH.R
