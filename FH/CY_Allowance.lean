/-
Pass from the discounted book value to the original allowance on eligible labels.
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

theorem Single.fsum_upper {l : F.ι} (e : Elig (2^j) (F.lab l)) :
    (F.lab l).fsum ≤ RR^2 := by
  have r := v.R1
  have a : ((F.lab l).m:ℝ) / 2 ^ j ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show (F.lab l).m < 2*2^j from e).le
  have b : RR ^ (3/2:ℝ) ≤ RR^2 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le r (by norm_num)
  refine (v.st.lab l).2.2.2.2.1.trans ?_
  calc
    _ ≤ (1:ℝ)/8 * RR^2 * 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (c.Rj R₀ j)]

theorem Single.book (l : F.ι) : 0 ≤ (F.lab l).book c.c₀ ∧ (F.lab l).book c.c₀ ≤ (F.lab l).A := by
  have a := (v.st.lab l).1.A0
  have b : 0 ≤ (F.lab l).fsum :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by
      linarith [((v.st.lab l).2.2.2.2.2 i).1,v.hc.pos.2.2.1]) _
  exact ⟨mul_nonneg a (Real.exp_pos _).le,
    mul_le_of_le_one_right a (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v.hc.c0.1.le b)))⟩

theorem Single.charge {l : F.ι} (e : Elig (2^j) (F.lab l)) :
    (F.lab l).A ≤ (F.lab l).book c.c₀ * Real.exp (c.c₀ * RR^2) := by
  have r := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (v.fsum_upper e) v.hc.c0.1.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (v.book l).1)
  unfold Label.book
  rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem Single.ratio {l : F.ι} (e : Elig (2^j) (F.lab l)) :
    (F.lab l).A ≤ dA RR c.c₀ (F.lab l) * B := by
  have k : 1 ≤ 6*RR^6 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ v.R1)
  exact (v.charge e).trans (mul_le_mul
    (le_mul_of_one_le_left (v.book l).1 k) v.cap.A (Real.exp_pos _).le
    (mul_nonneg (zero_le_one.trans k) (v.book l).1))

#print axioms Single.ratio
end FH.CY
