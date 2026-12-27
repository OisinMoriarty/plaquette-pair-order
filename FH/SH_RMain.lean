/-
  The coefficient of the inductive ratio depends on the fixed
  exponent and absolute constants only.
-/
import FH.SH_RAnchor
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {Csep T N L ζ m EL t rs : ℝ} {d : ℝ → ℝ}

theorem root_main (H : Setup Pal S.P c Q lam h (slotWidth Csep Q.s) x D)
    (n : Node Pal S.P c Q lam h x D W r I u) (hS : MOk P₀ c S)
    (R : Ready Pal S.P Csep Q.s) (hL : 0 ≤ L)
    (ht : ∀ f ∉ I, f.opp ∉ I → |u f| ≤ T) (hm : ∀ f ∉ I, f.opp ∈ I → |u f| ≤ N) :
    L * anchorCost S.P h W r I u + A.loss S.P 0 (slotWidth Csep Q.s) L 0 W.s I ≤
      L * (|mainC| + |rhoC P₀|) * regSum S.P h T N W r I +
        6 * A.delay P₀ 0 * (Q.s^(4*S.P.σ) * Q.s^2) := by
  have hw : 0 < W.s := by linarith [H.size n]
  have he := (A.extra_pos hS.exp.σpos).le
  have hr : A.factor + I.card * A.extra S.P.σ ≤ |rhoC P₀| := by
    rw [rhoC,← hS.same.σ]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (card6 I) he)).trans (le_abs_self _)
  obtain ⟨h1,h2⟩ := root_anchor H n ht hm
  have h3 := mul_le_mul hr h2 (by positivity) (abs_nonneg _)
  unfold A.loss
  rw [Wc,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_add]
  linarith only [mul_le_mul_of_nonneg_left h1 hL,mul_le_mul_of_nonneg_left h3 hL,root_delay n hS R]

def incidence (P : Params) (m s : ℝ) := m * P.C₀ * s^(2*P.σ)
def bulkK (P₀ : Params) := (1 + 2 * |P₀.C₀|) * (12 * (P₀.B:ℝ) + 8)

theorem incidence_nn (hd : D1 P c) (hm : 1 ≤ m) (hs : 0 ≤ Q.s) :
    0 ≤ incidence P m Q.s := by have := hd.C0pos;unfold incidence; positivity

theorem bulkK_big (P₀ : Params) : 2 ≤ bulkK P₀ := by
  unfold bulkK
  have he : 1 ≤ 1 + 2 * |P₀.C₀| := by linarith only [abs_nonneg P₀.C₀]
  have hp : 2 ≤ 12 * (P₀.B:ℝ) + 8 := by linarith only [Nat.cast_nonneg (α := ℝ) P₀.B]
  exact hp.trans (le_mul_of_one_le_left (by positivity) he)

theorem basis_root (H : Setup Pal S.P c Q lam h δ x D)
    (n : Node Pal S.P c Q lam h x D W r I u) (hS : MOk P₀ c S) :
    basis S.P h W r I ≤
      (12 * (P₀.B:ℝ) + 8) * (Q.s^2 + badVol S.P h W r I) := by
  have hw : 0 ≤ W.s := by linarith [H.size n]
  have h1 := mul_le_mul (card6 I) (pow_le_pow_left₀ hw n.root 2) (sq_nonneg _) (by norm_num)
  have h2 := (bad_local S.P h).nonneg hw 0 r I
  rw [bad_total] at h2
  rw [basis,bad_total,hS.same.B]
  have hb := Nat.cast_nonneg (α := ℝ) P₀.B
  linarith only [mul_nonneg hb h2,mul_le_mul_of_nonneg_left h1 hb,sq_nonneg Q.s]

#print axioms root_main
#print axioms basis_root
end FH.QG.SH.R
