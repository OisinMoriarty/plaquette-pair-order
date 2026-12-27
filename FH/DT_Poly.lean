/-
Polynomial moments of the number of events, with the correct volume scaling. The bare exponential moment pays the contribution from long histories.
-/
import FH.DT_ExpGap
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

namespace Alter

def tailC (k : ℕ) : ℝ := 2^k * k.factorial * Real.exp 1
def polyC (P₀ : Params) (c : DConst) (C₂ : ℝ) (k : ℕ) :=
  (2 * lenC P₀ c C₂ + 1)^k + tailC k

theorem tailC_pos (k : ℕ) : 0 < tailC k := by unfold tailC; positivity
theorem lenC_pos (P₀ : Params) (c : DConst) (C₂ : ℝ) : 0 < lenC P₀ c C₂ := by unfold lenC; positivity
theorem polyC_pos (P₀ : Params) (c : DConst) (C₂ : ℝ) (k : ℕ) : 0 < polyC P₀ c C₂ k := by
  have := tailC_pos k
  have := lenC_pos P₀ c C₂
  unfold polyC; positivity

theorem exp_polynomial {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) (k : ℕ) :
    (u+1)^k ≤ (2*L+1)^k + tailC k * (Real.exp (-L) * Real.exp u) := by
  have t0 := tailC_pos k
  by_cases h : u ≤ 2*L
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have e : ((u+1)/2)^k ≤ Real.exp ((u+1)/2) * k.factorial :=
    (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp _ (by positivity) k)
  calc (u+1)^k = 2^k * ((u+1)/2)^k := by rw [← mul_pow]; congr 1; ring
    _ ≤ 2^k * (Real.exp ((u+1)/2) * k.factorial) := by gcongr
    _ = 2^k * k.factorial * Real.exp ((u+1)/2) := by ring
    _ ≤ 2^k * k.factorial * Real.exp (1 + (-L + u)) := by gcongr; linarith
    _ = _ := by rw [tailC,Real.exp_add,Real.exp_add]; ring

variable {P P₀ : Params} {m : ℕ} {Φ : ℕ → History → ℝ} {w : V3_D}
  {S : State} {c : DConst} {A : PriorPreds} {D : ℝ}

theorem poly_law (ms : MeasT Φ m) {L : ℝ} (hL : 0 ≤ L)
    (exp : er (Real.exp (-L)) * ZperF P Φ m w enumX ≤ Zper P Φ m w) (k : ℕ) :
    ZperF P Φ m w (Poly k) ≤ er ((2*L+1)^k + tailC k) * Zper P Φ m w := by
  let X := fun _ : THist => er ((2*L+1)^k) * 1
  let Y := fun h : THist => er (tailC k) * (er (Real.exp (-L)) * enumX h)
  have t0 := tailC_pos k
  refine le_trans (b := ZperF P Φ m w (fun h => X h + Y h)) (zf_mono fun h => ?_) ?_
  · refine (ENNReal.ofReal_le_ofReal (exp_polynomial (Nat.cast_nonneg h.2.length) hL k)).trans ?_
    unfold X Y enumX
    rw [mul_one,ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul t0.le,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  · have hmX : HM X := fun _ _ _ => measurable_const
    rw [zf_add ms hmX]
    unfold X Y
    rw [zf_smul _ ENNReal.ofReal_ne_top,zf_smul _ ENNReal.ofReal_ne_top,zf_smul _ ENNReal.ofReal_ne_top,
      ZperF_one,ENNReal.ofReal_add (by positivity) t0.le,add_mul]
    exact add_le_add le_rfl (mul_le_mul_left' exp _)

theorem poly_bound {Φp : State → ℕ → FHG.MPot}
    (hd : b₀ ∣ m) (hm : 0 < m) (hw : Real.sqrt (V3_D.sq w) ≤ 1/2)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (pf : FHG.PotOkM S.P.ε₀ (Φp S m))
    {A' C₂ : ℝ} (a : A' ≤ C₂ * (m:ℝ)^3)
    (low : lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (tor Φp S) m w)) (k : ℕ) :
    ZperF S.P (tor Φp S) m w (Poly k) ≤
      er (polyC P₀ c C₂ k * (m:ℝ)^(3*k)) * Zper S.P (tor Φp S) m w := by
  have m1 : 1 ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm)
  have t0 := tailC_pos k
  have l0 := lenC_pos P₀ c C₂
  let L := lenC P₀ c C₂ * (m:ℝ)^3
  refine (poly_law (tor_meas pf) (L := L) (by unfold L; positivity) ?_ k).trans
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
  · refine (mul_le_mul_left' (act_exp hd hm hw hs pr (tor_size hs pr pf)) _).trans (le_trans ?_ (low_iff.1 low))
    rw [← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h : actC P₀ c ≤ S.P.p - C₂ + lenC P₀ c C₂ := by
      unfold lenC
      linarith [neg_le_abs S.P.p,hs.pr,le_abs_self c.Mp,le_abs_self (actC P₀ c),le_abs_self C₂]
    unfold L
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (m:ℝ)^3 by positivity)]
  · rw [polyC,add_mul,pow_mul,← mul_pow]
    unfold L
    exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (le_mul_of_one_le_right t0.le (one_le_pow₀ m1))

end Alter
end FH.DT
#print axioms FH.DT.Alter.poly_bound
