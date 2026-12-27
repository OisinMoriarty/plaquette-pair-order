/-
  Collapse the regular part of the recursion cost to the
  coefficients chosen before k. The logarithmic losses for time
  integration fit inside the terminal allowance.
-/
import FH.SH_RSetup
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {Csep T N L ζ m EL t rs : ℝ} {d : ℝ → ℝ}

def mainC := 101 * high + 96 * weight
def rhoC (P : Params) := A.factor + 6 * A.extra P.σ
def regSum (P : Params) (h T N : ℝ) (W : Box) (r : Record) (I : Finset Face) :=
  T^2*W.s^3 + N^2*W.s^3 + W.s^2 + rawSum P h W r I + W.s^(2+20*P.σ)

theorem card6 (I : Finset Face) : (I.card:ℝ) ≤ 6 := by
  exact_mod_cast ((Finset.card_le_univ I).trans (by decide) : I.card ≤ 6)

theorem root_anchor (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    (ht : ∀ f ∉ I, f.opp ∉ I → |u f| ≤ T) (hm : ∀ f ∉ I, f.opp ∈ I → |u f| ≤ N) :
    anchorCost P h W r I u ≤ |mainC| * regSum P h T N W r I ∧
    W.s^(2+20*P.σ) ≤ regSum P h T N W r I := by
  have hw : 0 ≤ W.s := by linarith [H.size n]
  have hc := kinetic_root hw ht hm
  have hr : 0 ≤ rawSum P h W r I := Finset.sum_nonneg fun T _ => div_nonneg
    (sq_nonneg _) (by unfold Tile.width;positivity)
  have hv : T^2*W.s^3 + N^2*W.s^3 ≤ regSum P h T N W r I :=
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right hr)).trans
      (le_add_of_nonneg_right (by positivity))
  have hl : rawSum P h W r I + 12 * W.s^2 ≤ 12 * regSum P h T N W r I := by
    unfold regSum
    linarith only [hr,show 0 ≤ T^2*W.s^3 by positivity,show 0 ≤ N^2*W.s^3 by positivity,
      Real.rpow_nonneg hw (2+20*P.σ)]
  have he := (flux_total H.B_pos n.size h r I).trans hl
  have h1 := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 101 * high by linarith only [high_one])
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 8 * weight by linarith only [weight_nn])
  refine ⟨?_,le_add_of_nonneg_left (by positivity)⟩
  rw [anchorCost,mainC,abs_of_nonneg (by linarith only [high_one,weight_nn])]
  linarith only [hc,h1,h2]

theorem root_delay (n : Node Pal S.P c Q lam h x D W r I u) (hS : MOk P₀ c S)
    (R : Ready Pal S.P Csep Q.s) :
    A.delay S.P 0 * A.timeFactor (slotWidth Csep Q.s) * I.card * A.area W.s ≤
      6 * A.delay P₀ 0 * (Q.s^(4*S.P.σ) * Q.s^2) := by
  have hs : 1 ≤ W.s := by linarith [B8 hS.d1,n.size]
  have hw : 0 < W.s := by linarith
  have hd := A.delay_nn P₀ (le_refl 0)
  have hp := A.time_pos (slotWidth Csep Q.s)
  have he : A.timeFactor (slotWidth Csep Q.s) * (1 + Real.log W.s) ≤ Q.s^(4*S.P.σ) :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log hw n.root)) hp.le).trans
      (R.clock_width hS.exp.σpos).2.2
  have h0 := Real.log_nonneg hs
  have h1 := mul_le_mul (card6 I) he (by positivity) (by norm_num)
  have h2 := mul_le_mul h1 (pow_le_pow_left₀ hw.le n.root 2) (sq_nonneg _) (by have := R.pos;positivity)
  rw [A.delay_le hS.same,A.area]
  linarith only [mul_le_mul_of_nonneg_left h2 hd]

#print axioms root_anchor
#print axioms root_delay
end FH.QG.SH.R
