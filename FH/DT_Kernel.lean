/-
The kernel charge for arbitrary prescribed interior moves, uniform in the induction data.
-/
import FH.DT_Small
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

def load (m : ℕ) : ℝ := 20 + 3*Real.sqrt (Real.log m)
theorem load_nn (m : ℕ) : 0 ≤ load m := by unfold load; positivity

def KBound (P : Params) (m : ℕ) (Φ : MPot) (U : ℝ) : Prop :=
  ∀ {lam : Record} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent},
    Unrestr (FHG.tbox m m) lam → StrictMono ts →
    (∀ i, Interior (FHG.tbox m m) (ts i) (ev i)) →
    Kins P m Φ lam ts ev 0 ≤ er (Real.exp (P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ) + load m * n))

theorem charge (P₀ : Params) {c : DConst} {cp : ℝ} (hcp : 0 ≤ cp) (hμ : 0 ≤ c.cμ)
    {A : PriorPreds} (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s) (C : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ {S : State} {D : ℝ} {m : ℕ} {Φ : MPot},
    SOk P₀ c S → SPrior_D A c S D → F4.PTie S.P cp → 0 < m → b₀ ∣ m →
    (m:ℝ) ≤ (1-c.cgap)*D → Prefix S m C Φ → KBound S.P m Φ U := by
  obtain ⟨W,hW,k⟩ := small P₀ hcp hμ
  refine ⟨W+(|C|+|X.C₂|+|Cp|+1),by positivity,?_⟩
  intro S D m Φ hs pr sup hm hb hmD pf lam n ts ev hl ht he
  have m0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have r0 : 0 ≤ (m:ℝ)^(2+S.P.σ) := by positivity
  rcases le_or_gt (m:ℝ) (Real.exp (S.Lam^2)) with l|l
  · have x : S.P.ε₀ * m ≤ 1 := by
      refine (mul_le_mul pr.e0 l m0.le (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_one_iff]
      nlinarith [sq_nonneg S.Lam]
    refine (k hs sup hm x pf.1 hl he).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h : 0 ≤ |C|+|X.C₂|+|Cp|+1 := by positivity
    linarith [mul_nonneg h r0,mul_nonneg (load_nn m) (Nat.cast_nonneg (α := ℝ) n)]
  · have y : 3/2*S.Df ≤ m := by
      have d : S.Df ≤ S.Lam := (le_self_pow₀ pr.df (by norm_num)).trans pr.lam
      linarith [sq_nonneg (S.Lam-3/4),Real.add_one_le_exp (S.Lam^2)]
    have hP := hA S m (pr.sides _ y hmD).2.1
    have hΛ : 0 ≤ S.Lam := le_trans (by positivity) pr.lam
    have x : 3*S.Lam + 20 ≤ load m := by
      rw [load,add_comm]
      gcongr
      exact Real.le_sqrt_of_sq_le ((Real.lt_log_iff_exp_lt m0).2 l).le
    have u : Kins S.P m Φ lam ts ev 0 = Kins S.P m Φ lam ts ev S.Lam := by
      rw [Kins,Kins,presG_eq hl he,presG_eq hl he]
    rw [u]
    refine (large hs.toStateOk hΛ hm hb pf hP hl ht he).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    linarith [mul_nonneg hW.le r0,mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℝ) n)]

end Charge
end FH.DT
#print axioms FH.DT.Charge.charge
