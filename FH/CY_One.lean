/-
Connect the one-rate model estimates to the finite comparison.
-/
import FH.CY_Finite
import FH.CN_OutB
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

structure Fuel (M : PM) (B : ℝ) (c : Cst) (R₀ : ℝ) (j : ℕ) : Prop where
  large : 3 ≤ B
  log : 1 ≤ Real.log B
  n : 2 * (c.Rj R₀ j)^6 ≤ B
  m : 2 * 2^j ≤ B
  A : Real.exp (c.c₀ * (c.Rj R₀ j)^2) ≤ B
  sum : Fintype.card M.Cell * Real.exp (c.c₀ * (c.Rj R₀ j)^2) ≤ B
  lower : 2 * Real.exp (c.Clow * (2*(c.Rj R₀ j))^3) ≤ B
  upper : Real.exp (c.Cn * (2*(c.Rj R₀ j))^3) ≤ B
  on : 8*c.Cv*(c.Rj R₀ j)^3 ≤ Real.log B
  scale : Real.exp (c.lam R₀ j * 2^j) ≤ B

structure Single (D : Domain M) (B : ℝ) (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ)
    (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (c : Cst) (C₅ R₀ : ℝ) (j : ℕ) (y : Fld) (U : Pot M) (F : Fam M g) : Prop where
  md : Mod6 M mG Ki ok g agree c C₅ R₀
  hc : c.Ok
  th : ThU c C₅ R₀
  hk : OkC ok
  bal : ∀ X G, ok X G → D.balanced G
  st : StartS mG ok agree c R₀ j U F
  h4 : 69984 * c.Cv ^ 2 ≤ c.C4
  y1 : ‖y‖ ≤ c.del R₀ (j+1)
  cap : Fuel M B c R₀ j

variable (v : Single D B mG Ki ok agree c C₅ R₀ j y U F)
include v

theorem Single.y0 : ‖y‖ ≤ c.del R₀ j := v.y1.trans (del_mon v.hc v.th.h1 (Nat.le_succ _))

theorem Single.R1 : 1 ≤ RR := Rj1 v.hc v.th.h1 _

theorem Single.basic (i : F.ι) : Basic D y (F.lab i) := by
  have l := (v.st.lab i).1
  refine ⟨l.m1,l.A0,l.inside,fun ω G θ s h => v.bal _ _ ((v.st.okm i).1 ω G θ s y h),?_,l.tri⟩
  obtain ⟨gd,e,_,z⟩ := l.gd
  filter_upwards [e] with θ h
  intro s t ω G
  refine ((z θ h s t).2.1 ω G y v.y0).trans ?_
  have i0 := ind01 (F.lab i) ω G s
  have k0 : 0 ≤ c.κ := by linarith [v.hc.k,le_max_right c.Ccl 0]
  exact (mul_le_of_le_one_right (mul_nonneg l.A0 (Real.exp_pos _).le) i0.2).trans
    (mul_le_of_le_one_right l.A0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

#print axioms Single.basic
end FH.CY
