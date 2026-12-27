/-
The denominator is bounded away from zero on the admitted zero-net trials used in the comparison.
-/
import FH.CY_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.PB FH.BR FH.R6
open FH.R5 (Ok5 TC TCl)
open FH.R6.CN (ThU StartS)
variable {M : PM} {g R₀ B C₅ : ℝ} {j n : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M g} {L : Label M g} {D : Domain M} {c : Cst}
  {Q : M.Cb} {a : M.Pt} {ω : M.Hist} {G : ML M}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
local notation "RR" => c.Rj R₀ j

variable (v : Single D B mG Ki ok agree c C₅ R₀ j y U F)
include v

omit v in
theorem real_lower {p r B : ℝ} {z : ℂ}
    (l : Real.exp (-r) ≤ p) (k : 2 * Real.exp r ≤ B)
    (h : ‖z / (p:ℂ) - 1‖ ≤ 1/2) : 1 ≤ B * ‖z‖ := by
  have p0 := (Real.exp_pos _).trans_le l
  have w : (1:ℝ)/2 ≤ ‖z / (p:ℂ)‖ := by
    have t := norm_sub_norm_le (1:ℂ) (z / (p:ℂ))
    rw [norm_one,norm_sub_rev] at t
    linarith
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p0.le,le_div_iff₀ p0] at w
  have a : 1 ≤ Real.exp r*p := by
    calc _ = Real.exp r*Real.exp (-r) := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left l (Real.exp_pos _).le
  exact a.trans ((by linarith [mul_le_mul_of_nonneg_left w (Real.exp_pos r).le] :
    Real.exp r*p ≤ 2*Real.exp r*‖z‖).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _)))

theorem Single.den (t : TC M a RR Q) (ω : M.Hist) (G : ML M)
    (off : ¬M.has (M.B a (4*RR)) G)
    (e : M.net Q (M.ext Q ω G) = 0) (h : M.adm g Q (M.ext Q ω G)) :
    1 ≤ B * ‖Dint (g:=g) U y Q (M.ext Q ω G)‖ := by
  have p := R6.CN.plainQ v.md v.hc v.th t off ω
  have s : R6.CN.Realized M Q (M.ext Q ω G) := ⟨ω,G,rfl⟩
  have b := (v.st.lc.C13 Q _ t.s1 t.s2 h p).2 s
  rw [FH.B.gPow,e,if_pos rfl,one_mul] at b
  have d := R6.CN.D0top v.md v.hc v.th v.st t h p
  have j1 := ENNReal.toReal_mono d b
  change (ENNReal.ofReal (Real.exp (-(c.Clow * M.side Q ^ 3)))).toReal ≤ _ at j1
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at j1
  refine real_lower j1 (le_trans ?_ v.cap.lower)
    (R6.CN.D_ratio v.md v.hc v.th v.st t h p s v.hk v.y1)
  have q := v.R1.trans t.s1
  have k := v.hc.pos.2.1
  have r := t.s2
  gcongr

#print axioms Single.den
end FH.CY
