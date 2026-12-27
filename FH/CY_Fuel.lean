/-
One exponential envelope suffices for every common stage on a fixed torus.
-/
import FH.CY_Scale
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

theorem Control.fuel (r : Control c R₀) (s : RR ≤ L₀)
    (k : (Fintype.card M.Cell : ℝ) ≤ 4*L₀^3) : Fuel M (envelope L₀) c R₀ j := by
  have w := (Rj_ge0 r.hc r.r1 j).trans s
  have d := r.r1.trans w
  have r1 := Rj1 r.hc r.r1 j
  have t := r.weight j
  have d1 := one_le_pow₀ d (n:=6)
  have d2 := pow_le_pow_right₀ d (by decide : 2 ≤ 6)
  have d3 := pow_le_pow_right₀ d (by decide : 3 ≤ 6)
  have d4 := pow_le_pow_right₀ d (by decide : 4 ≤ 6)
  have p := pow_le_pow_left₀ (zero_le_one.trans r1) s 6
  have x : L₀ ≤ L₀^6 := by simpa using pow_le_pow_right₀ d (by decide : 1 ≤ 6)
  have z := Real.add_one_le_exp (16 * L₀^6)
  obtain ⟨_,_,k0,cv,cn,cl⟩ := r.cap
  have a : c.c₀ * RR^2 ≤ L₀^3 := by
    rw [show L₀^3 = L₀ * L₀^2 by ring]
    exact mul_le_mul (k0.trans w) (pow_le_pow_left₀ (zero_le_one.trans r1) s 2)
      (sq_nonneg _) (by linarith)
  have b : ∀ u : ℝ, u ≤ R₀ → u * (2*RR)^3 ≤ 8*L₀^4 := by
    intro u h
    have m := mul_le_mul (h.trans w)
      (pow_le_pow_left₀ (by linarith : 0 ≤ 2*RR) (by linarith : 2*RR ≤ 2*L₀) 3)
      (by positivity) (by linarith)
    linarith
  unfold envelope
  refine ⟨by linarith,by rw [Real.log_exp];linarith,by linarith,by linarith,
    Real.exp_le_exp.mpr (by linarith),?_,?_,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right ((k.trans ?_) : (Fintype.card M.Cell:ℝ) ≤ Real.exp (4*L₀^3))
      (Real.exp_pos _).le).trans ?_
    · linarith [Real.add_one_le_exp (4*L₀^3)]
    rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)
  · refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2] : (2:ℝ) ≤ Real.exp 2)
      (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith [b _ cl])
  · exact Real.exp_le_exp.mpr (by linarith [b _ cn])
  · rw [Real.log_exp];linarith [b _ cv]
  apply Real.exp_le_exp.mpr
  linarith [r.lambda (j:=j),pow_le_pow_left₀ (zero_le_one.trans r1) s 2]

#print axioms Control.fuel
end FH.CY
