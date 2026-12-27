/-
  Total cost at the initial raw node. The coefficient multiplying
  the inductive ratio is fixed independently of k and of the
  terminal reserve.
-/
import FH.SH_RRootMass
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {Csep T N L ζ m EL t rs : ℝ} {d : ℝ → ℝ}

def tail (P : Params) (s h ζ EL t rs : ℝ) (W : Box) (r : Record) (I : Finset Face) :=
  s^(4*P.σ) * bulk P s h EL W r I + max rs (2*s^ζ) * s^P.σ * t / s + s^2*(1 + Real.log s)
def finalK (P₀ : Params) (c : DConst) := 6 * A.delay P₀ 0 + terminalK P₀ c * bulkK P₀

theorem finalK_nn (P₀ : Params) (c : DConst) : 0 ≤ finalK P₀ c :=
  add_nonneg (mul_nonneg (by norm_num) (A.delay_nn P₀ le_rfl))
    (mul_nonneg (terminalK_pos _ _).le (by linarith [bulkK_big P₀]))

theorem root_reserve (H : Setup Pal S.P c Q lam h δ x (Q.s ^ ζ))
    (n : Node Pal S.P c Q lam h x (Q.s ^ ζ) W r I u) (hS : MOk P₀ c S)
    (ht : RootTests S.P m (m * S.P.C₀) ζ EL t Q lam)
    (hm : 1 ≤ m) (hm' : m ≤ 2) (hEL : 0 ≤ EL) (ht' : 0 < t)
    (he : 2 * Q.s ^ ζ * tally (fee d I) r ≤
        2 * (max rs (2 * Q.s ^ ζ) * Q.s ^ S.P.σ * t / Q.s)) :
    Q.s ^ (4*S.P.σ) * Q.s^2 ≤ tail S.P Q.s h ζ EL t rs W r I ∧
      reserveT S.P h (Q.s ^ ζ) (incidence S.P m Q.s) (Q.s ^ (4*S.P.σ)) d W r I ≤
        bulkK P₀ * tail S.P Q.s h ζ EL t rs W r I := by
  have hw : 0 < W.s := by linarith [H.size n]
  have hq : 1 ≤ Q.s := by linarith [H.size n,n.root]
  have hq0 := zero_lt_one.trans_le hq
  have h1 := (bad_local S.P h).nonneg hw.le 0 r I
  rw [bad_total] at h1
  have h2 : Q.s^2 ≤ bulk S.P Q.s h EL W r I :=
    ((le_add_of_nonneg_right h1).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (Real.rpow_nonneg hq0.le _)))).trans (le_add_of_nonneg_right hEL)
  have h3 : 0 ≤ max rs (2 * Q.s ^ ζ) * Q.s ^ S.P.σ * t / Q.s := by positivity
  have h4 : 0 ≤ Q.s^2 * (1 + Real.log Q.s) := by have := Real.log_nonneg hq; positivity
  have h5 := Real.rpow_nonneg hq0.le (4*S.P.σ)
  refine ⟨((mul_le_mul_of_nonneg_left h2 h5).trans (le_add_of_nonneg_right h3)).trans
    (le_add_of_nonneg_right h4),?_⟩
  have h6 := mul_le_mul_of_nonneg_left (root_mass H n hS ht hm hm' hEL) h5
  have h7 := mul_le_mul_of_nonneg_right (bulkK_big P₀) h3
  have h8 := mul_nonneg (show 0 ≤ bulkK P₀ by linarith [bulkK_big P₀]) h4
  unfold reserveT tail
  linarith only [h6,he,h7,h8]

theorem root_loss (H : Setup Pal S.P c Q lam h (slotWidth Csep Q.s) x (Q.s ^ ζ))
    (n : Node Pal S.P c Q lam h x (Q.s ^ ζ) W r I u) (hS : MOk P₀ c S)
    (R : Ready Pal S.P Csep Q.s) (hi : I.Nonempty) (hL : 0 ≤ L)
    (hT : ∀ f ∉ I, f.opp ∉ I → |u f| ≤ T) (hN : ∀ f ∉ I, f.opp ∈ I → |u f| ≤ N)
    (ht : RootTests S.P m (m * S.P.C₀) ζ EL t Q lam)
    (hm : 1 ≤ m) (hm' : m ≤ 2) (hEL : 0 ≤ EL) (ht' : 0 < t) (rs : ℝ) :
    ∃ d, Charges (qAp S.P Q.s) lam.clock d ∧
      loss P₀ c S.P h (slotWidth Csep Q.s) (Q.s ^ ζ) (incidence S.P m Q.s) (Q.s ^ (4*S.P.σ))
        L d W r I u ≤ L * (|mainC| + |rhoC P₀|) * regSum S.P h T N W r I +
          finalK P₀ c * tail S.P Q.s h ζ EL t rs W r I := by
  obtain ⟨d,hd,he⟩ := root_clock_cost H n hi ht hm' ht' rs
  obtain ⟨h1,h2⟩ := root_reserve H n hS ht hm hm' hEL ht' he
  have h3 := mul_le_mul_of_nonneg_left h1 (A.delay_nn P₀ le_rfl)
  have h4 := mul_le_mul_of_nonneg_left h2 (terminalK_pos P₀ c).le
  refine ⟨d,hd,?_⟩
  unfold loss finalK
  linarith only [root_main H n hS R hL hT hN,h3,h4]

#print axioms root_loss
end FH.QG.SH.R
