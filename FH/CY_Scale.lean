/-
Elementary envelope bounds for the constants of a common stage.
-/
import FH.CY_Envelope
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

variable {L₀ : ℝ}

def floorC (c : Cst) : ℝ :=
  max 2 (max c.CP (max c.ϱ (max c.c₀ (max c.Cv (max c.Cn c.Clow)))))

def envelope (x : ℝ) := Real.exp (16 * x^6)

structure Control (c : Cst) (R₀ : ℝ) : Prop where
  hc : c.Ok
  floor : floorC c ≤ R₀

variable (r : Control c R₀)
include r

theorem Control.r2 : 2 ≤ R₀ := (le_max_left _ _).trans r.floor
theorem Control.r1 : 1 ≤ R₀ := le_trans (by norm_num) r.r2
theorem Control.cap : c.CP ≤ R₀ ∧ c.ϱ ≤ R₀ ∧ c.c₀ ≤ R₀ ∧ c.Cv ≤ R₀ ∧ c.Cn ≤ R₀ ∧ c.Clow ≤ R₀ := by
  have h := r.floor
  simp only [floorC,max_le_iff] at h
  exact h.2

theorem Control.weight (j : ℕ) : 2^j ≤ c.Rj R₀ j :=
  (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) j).trans
    ((le_mul_of_one_le_left (by positivity) r.r1).trans (Rj_ge r.hc r.r1 j))

theorem Control.nu : R₀ ^ c.ν ≤ R₀ := by
  have n : c.ν ≤ 1 := by
    by_contra! e
    have k := Real.rpow_le_rpow_of_exponent_le (by linarith [r.hc.r.1] : 1 ≤ c.ϱ) e.le
    rw [Real.rpow_one] at k
    have s : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [r.hc.r.1,r.hc.n.2.1]
  simpa using Real.rpow_le_rpow_of_exponent_le r.r1 n

theorem Control.lambda : c.lam R₀ j * 2^j ≤ 8 * c.Rj R₀ j ^ 2 := by
  have a := Rj_ge0 r.hc r.r1 j
  have r1 := Rj1 r.hc r.r1 j
  have k := r.weight j
  have l : 2 * Real.log (2*RR) + 2 * Real.log c.ϱ ≤ 6*RR := by
    have m := Real.log_le_sub_one_of_pos (by linarith : 0 < 2*RR)
    have p := Real.log_le_sub_one_of_pos (by linarith [r.hc.r.1] : 0 < c.ϱ)
    linarith [r.cap.2.1]
  have cp := r.hc.P
  rw [R6.CN.lam_eq r.hc r.r1,add_mul,div_mul_cancel₀ _ (by positivity)]
  have u := mul_le_mul (by linarith [r.nu] : 1+R₀^c.ν ≤ 2*RR) k (by positivity) (by linarith)
  have v := (mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ c.CP)).trans
    (mul_le_mul_of_nonneg_right (r.cap.1.trans a) (by linarith))
  linarith

#print axioms Control.lambda
end FH.CY
