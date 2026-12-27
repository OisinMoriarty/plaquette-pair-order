/-
Derive the common dominating estimate from the rate-one crude kernel bound and recover the residual allowance.
-/
import FH.CY_Estimate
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

theorem Single.eps : c.eps R₀ j ≤ 1 ∧ 1 ≤ B * c.eps R₀ j := by
  have r := v.R1
  have r0 := zero_lt_one.trans_le r
  have h1 := exp200 v.hc v.th.h1 j
  have h2 : c.C4 ≤ RR := by linarith [v.th.h2,Rj_ge0 v.hc v.th.h1 j,v.th.h1]
  have h3 := v.hc.pos.2.2.2.2
  unfold Cst.eps
  constructor
  · calc _ ≤ RR * RR^12 * (1 / RR^200) := by gcongr
      _ = 1 / RR^187 := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)];exact one_le_pow₀ r
  calc
    _ = Real.exp (c.lam R₀ j * 2^j) * (1 * Real.exp (-(c.lam R₀ j * 2^j))) := by
      rw [one_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero]
    _ ≤ _ := mul_le_mul v.cap.scale (mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le h3 (one_le_pow₀ r)) (Real.exp_pos _).le)
      (by positivity) ((Real.exp_pos _).le.trans v.cap.scale)

theorem Single.frame {K : M.Cb → M.Hist → ℕ} (stable : Stable D g RR)
    (cr : Crude6 M K (fun _ => D.balanced) 1 c.Cn c.ys) :
    Frame D g g B RR (c.eps R₀ j) y := by
  refine ⟨v.cap.large,zero_le_one.trans v.R1,v.md.rate.1,v.md.rate.2,le_rfl,
    v.eps.1,v.eps.2,stable,?_⟩
  intro a Q t e A b h _
  have hy : ‖y‖ ≤ c.ys := v.y0.trans (del_mon v.hc v.th.h1 (Nat.zero_le j))
  have r := v.R1.trans t.s1
  have u := cr Q e A y (.inr b) (fun z hz => t.deep _ (h _ hz)) hy r
    (fun p => (one_ne_zero p).elim)
  have k : FH.B.gPow 1 (M.net Q e) = 1 := by simp [FH.B.gPow]
  rw [k,one_mul] at u
  let μ := M.ker 1 Q A e
  let f : M.Hist → ℝ := fun z => ‖M.wi Q y z‖
  have p : ∀ᵐ z ∂μ, 0 ≤ f z := ae_of_all _ fun _ => norm_nonneg _
  have m : Measurable f := ((v.md.ms.mwi y).comp (measurable_const.prodMk measurable_id)).norm
  have l : ∫⁻ z, ENNReal.ofReal (f z) ∂μ ≤ ENNReal.ofReal B := by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)))).trans
        (u.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ v.cap.upper)))
    have cn := v.hc.pos.1
    have q := t.s2
    gcongr
  refine ⟨⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal p).mpr
    (l.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p m.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans_eq
    (ENNReal.toReal_ofReal ((Real.exp_pos _).le.trans v.cap.A))

#print axioms Single.frame
end FH.CY
