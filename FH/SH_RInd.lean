/-
  Direct induction to the finite-box lower estimate. The induction
  measure is the last dyadic level. Every step passes P5At to a
  strictly smaller side, and every split has already paid for the
  associated slot integration.
-/
import FH.SH_RLeaf
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {C U L : ℝ} {d : ℝ → ℝ} {z : V8 → Record} {w : E12 → ℝ}

theorem Setup.fill (H : Setup Pal S.P c Q lam h δ x D) (hS : MOk P₀ c S)
    (hc : 0 ≤ C) (hd : Charges (qAp S.P Q.s) lam.clock d)
    (hg : R7.Lg P₀.τ (4 * S.P.σ) Q.s) (hL : 0 ≤ L)
    (n : Node Pal S.P c Q lam h x D W r I u) (hP : P5At c Pal L S W.s)
    {e : Ext} (he : e.ok W r) :
    lower (S.P.p * W.vol - loss P₀ c S.P h δ D C (Q.s ^ (4 * S.P.σ)) L d W r I u)
      (Zfree S 0 e W r) := by
  induction hJ : lastLevel S.P.B W.s using Nat.strong_induction_on
    generalizing W r I u e with
  | h j ih =>
    have hw : 1 ≤ W.s := by linarith [H.size n]
    have hσ := hS.exp.σpos
    have hD : 0 ≤ D := (Nat.cast_nonneg _).trans H.largeD
    have hu : 0 ≤ Q.s ^ (4 * S.P.σ) := Real.rpow_nonneg ((zero_le_one.trans hw).trans n.root) _
    rcases Finset.eq_empty_or_nonempty I with rfl|hi
    · exact A.weaken (regular_le hσ hw hL hc hu hD hd.nn P₀ c h δ r u) (H.regular n he hP)
    by_cases hs : cut S.P h W r I
    · let F (v : V8) (r' : Record) (u' : Face → ℝ) :=
        S.P.p * (ch W v).vol -
          loss P₀ c S.P h δ D C (Q.s ^ (4 * S.P.σ)) L d (ch W v) r' (A.junior I v) u'
      refine H.step hS hS.supp n hs hi he F _ ?_ ?_ ?_
      · intro v r' r'' u' h1 h2
        dsimp only [F]
        rw [loss_congr h1 h2]
      · intro v r' u' n'
        have hj : lastLevel S.P.B (ch W v).s < j := by
          rw [← hJ,last_half H.B_pos hs.1,ch_s]
          exact Nat.lt_succ_self _
        have hp : P5At c Pal L S (ch W v).s := fun V s a b ext h1 h2 h3 =>
          hP V s a b ext h1 h2 (h3.trans (by rw [ch_s];linarith))
        exact ih _ hj n' hp (e := .open_) trivial rfl
      · intro w wire z links
        dsimp only [F]
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,vol_sum (H.control n hi hs).big,sub_sub]
        exact sub_le_sub_left (loss_step H n P₀ hi hs links wire hσ hc hu hL d) _
    exact A.weaken (terminal_le hσ hi hw hL P₀ c h δ D C _ d r u)
      (H.terminal n hS.toStateOk hi hs hc hd hg e)

#print axioms Setup.fill
end FH.QG.SH.R
