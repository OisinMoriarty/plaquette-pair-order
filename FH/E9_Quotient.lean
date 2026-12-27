/-
FH.E9_Quotient. Directional difference quotients and their smooth bounds.
-/
import FH.E9_Increment
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}

def tick (n : ℕ) := (1 : ℝ)/(n+1)
theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick;positivity
theorem tick_le (n : ℕ) : tick n ≤ 1 := by
  rw [tick,div_le_iff₀ (by positivity)]
  simp

theorem tick_tend : Tendsto tick atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem tick_right : Tendsto tick atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tick_tend
    (Eventually.of_forall tick_pos)

def dq (f : V → ℝ) (v : V) (n : ℕ) (y : V) := (tick n)⁻¹ * diff f (tick n • v) y
def directional (P : V → V) (v : V) (y : V) := dot (P y) v

theorem dq_pt (hf : Smooth f) (v y : V) :
    Tendsto (fun n => dq f v n y) atTop (𝓝 (directional (grad f) v y)) := by
  have b := (along hf y v 0).tendsto_slope_zero_right.comp tick_right
  simpa only [directional,dq,diff,Function.comp_def,zero_add,zero_smul,add_zero,
    smul_eq_mul] using b

theorem tick_small (v : V) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ‖tick n • v‖ < δ := by
  have b := (tick_tend.smul_const v).norm
  rw [zero_smul,norm_zero] at b
  exact b.eventually (gt_mem_nhds hd)

theorem dq_cont (hf : Continuous f) (v : V) (n : ℕ) : Continuous (dq f v n) :=
  continuous_const.mul ((hf.comp (continuous_id.add continuous_const)).sub hf)

theorem d_cont (hp : Continuous P) (v : V) : Continuous (directional P v) :=
  dot_c hp continuous_const

theorem dq_bound (hf : Smooth f) (v : V) (n : ℕ) (x : V)
    (h : ∀ y ∈ Metric.closedBall x ‖v‖, sq (grad f y) ≤ M) :
    (dq f v n x)^2 ≤ sq v * M := by
  have t := tick_pos n
  have b := along_sq hf x (tick n • v)
  have e : (∫ s in unitI, sq (grad f (x + s • tick n • v))) ≤ M := by
    have c : Continuous fun s : ℝ => sq (grad f (x + s • tick n • v)) :=
      sq_cont.comp ((grad_cont' hf).comp (continuous_const.add (continuous_id.smul continuous_const)))
    refine le_trans ?_ (le_of_eq (show (∫ _ in unitI, M) = M by simp [unitI]))
    refine setIntegral_mono_on c.integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc fun s hs => h _ ?_
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_pos t]
    exact (mul_le_of_le_one_left (by positivity) hs.2).trans
      (mul_le_of_le_one_left (norm_nonneg _) (tick_le n))
  have a := b.trans (mul_le_mul_of_nonneg_left e (sq_nn _))
  rw [sq_smul] at a
  rw [dq,mul_pow,diff]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq (by field_simp)

#print axioms dq_bound
end FHE.Interior
