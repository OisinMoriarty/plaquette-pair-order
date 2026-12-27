/-
FH.Y7_Schwarz. A first difference with the C.12 analytic budget at each generation.
-/
import FH.E8_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.C FH.R6 Classical
local notation "er" => ENNReal.ofReal

/-- Schwarz on the complex line through the field. Use the same scalar
majorant as for the second difference, with just one power of the increment. -/
theorem first {f : Fld → ℂ} {δ N : ℝ} (hδ : 0 < δ) (δ1 : δ ≤ 1)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hb : ∀ z, ‖z‖ ≤ δ → ‖f z‖ ≤ N)
    {h : Fld} (hh : ‖h‖ ≤ δ / 2) :
    ‖f h - f 0‖ ≤ 16 / δ^2 * ‖h‖ * N := by
  have h0 := hb 0 (by simpa using hδ.le)
  have n0 := (norm_nonneg _).trans h0
  by_cases hz : h = 0
  · subst h; simp
  have hp := norm_pos_iff.mpr hz
  let r := δ / ‖h‖
  have hr : 1 < r := (lt_div_iff₀ hp).2 (by linarith)
  have mem : (1:ℂ) ∈ Metric.ball (0:ℂ) r := by simpa using hr
  have mem' : ∀ z ∈ Metric.ball (0:ℂ) r, ‖z • h‖ < δ := by
    intro z a
    have x : ‖z‖ < r := by simpa using a
    rw [norm_smul]; exact (lt_div_iff₀ hp).mp x
  have an : DifferentiableOn ℂ (fun z : ℂ => f (z • h)) (Metric.ball 0 r) := by
    exact hf.comp (differentiable_id.smul_const h).differentiableOn fun z a =>
      by simpa using mem' z a
  have t : ‖f h - f 0‖ ≤ 2*N/r := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have r0 : 0 < r := by linarith
    have b := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 2*N + η*r) an
      (fun z hz => by
        rw [Metric.mem_ball,dist_eq_norm]
        simp only [zero_smul]
        exact (norm_sub_le _ _).trans_lt (by
          linarith only [hb (z • h) (mem' z hz).le,h0,mul_pos hη r0])) mem
    rw [dslope_of_ne _ one_ne_zero,slope_def_field] at b
    simp only [one_smul,zero_smul,sub_zero,div_one] at b
    exact b.trans_eq (by rw [add_div,mul_div_cancel_right₀ _ r0.ne'])
  rw [show 2*N/r = 2*δ/δ^2 * ‖h‖ * N by unfold r;field_simp] at t
  refine t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (sq_nonneg δ)) hp.le) n0)
  linarith

variable {M : PM} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {R₀ : ℝ}

theorem val_le (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M}
    (hp : PotOkC agree c R₀ j U) (a : U.ι) (ω : M.Hist) (G : ML M)
    {h : Fld} (hh : ‖h‖ ≤ c.del R₀ j / 2) :
    er ‖U.val a ω G h - U.val a ω G 0‖ ≤
    er (16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖) * supN (c.del R₀ (U.gen a + 1)) (U.val a) := by
  have dm := del_mon hc h1 (hp a).1
  have dp := PF.del_pos hc h1 (U.gen a + 1)
  have k : c.del R₀ (U.gen a+1) ≤ 1 := by
    apply (del_mon hc h1 (Nat.zero_le _)).trans
    change c.ys ≤ 1; linarith [hc.s.2.2]
  by_cases t : supN (c.del R₀ (U.gen a + 1)) (U.val a) = ⊤
  · by_cases h0 : h = 0
    · subst h0; simp
    have : 0 < 16 / c.del R₀ (U.gen a + 1)^2 * ‖h‖ := by have := norm_pos_iff.2 h0; positivity
    rw [t,ENNReal.mul_top (ENNReal.ofReal_pos.mpr this).ne'];exact le_top
  have b := first (N := (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal)
    dp k ((hp a).2.2.2.1 ω G) (fun y hy => toR t hy ω G) (h := h) (by linarith)
  refine (ENNReal.ofReal_le_ofReal b).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal t]

#print axioms first
#print axioms val_le
end FH.Y7
