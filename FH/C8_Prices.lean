/-
Choose the leading cost independently of the depth. The term proportional to the square root of the good-core tolerance may depend on depth.
-/
import FH.C8_Growth
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {P₀ : Params} {A : PriorPreds} {ok : State → ℝ → Prop} {R : Run A P₀ c}
  {j : ℕ} {hk : 5 ≤ k} {v : V3_D} {M c₁ ε ω a C₅ Cξ κ B r s D : ℝ}


def price₅ (M : ℝ) := c5Cost M + 32*(M+1)
def priceξ (k : ℕ) := 2 + 72*((2:ℝ)^k)^2 * (traceAmp k + 2)
def factor (M : ℝ) (k : ℕ) (ω ε : ℝ) := price₅ M + priceξ k * (Real.sqrt ω + ε)

theorem price₅_ge (hm : 0 ≤ M) : c5Cost M ≤ price₅ M := by unfold price₅; linarith
theorem price₅_full (M : ℝ) : 32*(M+1) ≤ price₅ M := by unfold price₅ c5Cost;nlinarith
theorem priceξ_nn (k : ℕ) : 0 ≤ priceξ k := by
  have := traceAmp_pos k
  unfold priceξ; positivity

theorem factor_ge (M : ℝ) (k : ℕ) (ω : ℝ) (he : 0 ≤ ε) :
    32*(M+1) ≤ factor M k ω ε :=
  (price₅_full _).trans (le_add_of_nonneg_right (mul_nonneg (priceξ_nn _) (by positivity)))

theorem factor_pay (hm : 0 ≤ M) (k : ℕ) (ω : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) :
    ε + M + 72*((2:ℝ)^k)^2 * margin k ω ε ≤ factor M k ω ε := by
  have l : ε + M ≤ price₅ M := le_trans (by linarith) (price₅_full M)
  refine add_le_add l ?_
  have h : margin k ω ε ≤ (traceAmp k + 2) * (Real.sqrt ω + ε) := by
    unfold margin
    nlinarith [mul_nonneg (traceAmp_pos k).le he,Real.sqrt_nonneg ω]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 72*((2:ℝ)^k)^2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

structure Enough (P : Params) (c : DConst) (Pal : Palette) (k : ℕ) (M ω ε a s : ℝ) : Prop where
  h1 : 1 ≤ s / 2^k
  h2 : ((2:ℝ)^k)^3 ≤ s / 2^k
  h3 : 3 * s ^ P.ζ ≤ s / 2^k
  h4 : Wall.roomCost k ≤ Pal.len * s^3
  h5 : ε * a ≤ 1
  h6 : traceAmp k * a ≤ 1
  h7 : factor M k ω ε * a * (2*P.B)^2 ≤ 1
  h8 : ∀ J : ℕ, (2:ℝ)^J ≤ s →
      shellErr J c.k₀ P.B ≤ ε * a * (s / 2^k) / 8

theorem enough (R : Run A P₀ c) (j k : ℕ) (Pal : Palette) (M ω : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, Enough (R.S n).P c Pal k M ω ε (tempo R n) (sideR R j n) := by
  have s := side_top R j
  have st := s.atTop_div_const (by positivity : 0 < (2:ℝ)^k)
  have ts := tempo_small R
  have h5 := ts.const_mul ε
  have h6 := ts.const_mul (traceAmp k)
  have h7 := (ts.const_mul (factor M k ω ε)).mul_const ((2*(P₀.B:ℝ))^2)
  rw [mul_zero] at h5 h6
  rw [mul_zero,zero_mul] at h7
  have h4 := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp s).const_mul_atTop Pal.hlen
  filter_upwards [st.eventually_ge_atTop 1,st.eventually_ge_atTop ((2^k)^3),deep R j k,
    h4.eventually_ge_atTop (Wall.roomCost k),h5.eventually_le_const one_pos,h6.eventually_le_const one_pos,
    h7.eventually_le_const one_pos,envelope R j k he c.k₀ P₀.B] with n a b d e f g h l
  refine ⟨a,b,d,e,f,g,?_,?_⟩
  · rw [(R.ok n).same.B];exact h
  · rw [(R.ok n).same.B];exact l

end FH.C8
#print axioms FH.C8.enough
#print axioms FH.C8.factor_pay
