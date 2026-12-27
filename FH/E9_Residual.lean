/-
FH.E9_Residual. Uniform control of the error in directional difference quotients by smooth approximants.
-/
import FH.E9_Second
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

theorem smooth_pair (hf : Smooth f) (s : ℝ) (x : V) : W12 (Qs s x) f (grad f) :=
  ⟨cont_box hf.continuous s x,by_comp fun i => cont_box (grad_cont hf i) s x,fun _ e => ibp hf e⟩

theorem const_pair (c s : ℝ) (x : V) : W12 (Qs s x) (fun _ => c) (fun _ => 0) := by
  have e : grad (fun _ => c) = fun _ => 0 := by funext y i; simp [grad]
  rw [←e]
  exact smooth_pair contDiff_const s x

theorem _root_.FHE.L2v.dir (hp : L2v U P) (v : V) : L2s U (directional P v) := by
  have m : Measurable (directional P v) := by
    unfold directional dot
    have g := hp.1
    fun_prop
  apply L2s.of_sq m
  refine Integrable.mono' (hp.isq.const_mul (sq v)) (m.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact dot_sq _ _

theorem dir_mass (h : L2v U P) (v : V) :
    mass₂ U (directional P v) ≤ sq v * en U P := by
  rw [en,←integral_const_mul]
  exact integral_mono (h.dir v).isq (h.isq.const_mul _)
    fun y => (dot_sq _ _).trans_eq (mul_comm _ _)

theorem dq_mass (h : W12 (Qs R x) u P) (hv : ‖tick n • v‖ + s < R) :
    mass₂ (Qs s x) (dq u v n) ≤ sq v * en (Qs R x) P := by
  have a := weak_diff h hv
  rw [sq_smul] at a
  have b := tick_pos n
  unfold dq
  rw [mass₂_smul]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq (by field_simp)

def err (f : V → ℝ) (P : V → V) (v : V) (n : ℕ) (y : V) :=
  dq f v n y - directional P v y

theorem err₂ (h : W12 (Qs R x) u P) (hv : ‖tick n • v‖ + s ≤ R) :
    L2s (Qs s x) (err u P v n) :=
  ((h.fn.delta hv).smul _).sub
    ((h.gr.mono (box_sub (by linarith only [hv,norm_nonneg (tick n • v)]) x)).dir v)

theorem err_bound (h : W12 (Qs R x) u P) (hv : ‖tick n • v‖ + s < R) :
    mass₂ (Qs s x) (err u P v n) ≤ 4 * sq v * en (Qs R x) P := by
  have b := box_sub (by linarith only [hv,norm_nonneg (tick n • v)] : s ≤ R) x
  have a : L2s (Qs s x) (dq u v n) := (h.fn.delta hv.le).smul _
  have e := mass₂_add a (((h.gr.dir v).mono b).smul (-1))
  rw [mass₂_smul] at e
  simp only [neg_one_mul,←sub_eq_add_neg] at e
  have c := (mass₂_le (h.gr.dir v) b).trans (dir_mass h.gr v)
  exact e.trans (by linarith only [dq_mass h hv,c])

theorem err_sub (h : W12 (Qs R x) u P) (hf : Smooth f) (hv : ‖tick n • v‖ + s < R) :
    mass₂ (Qs s x) (err u P v n) ≤ 2*(mass₂ (Qs s x) (err f (grad f) v n) +
      4 * sq v * en (Qs R x) (fun y => grad f y - P y)) := by
  have g := smooth_pair hf R x
  have k := g.minus h
  have z := mass₂_add (err₂ g hv.le) ((err₂ k hv.le).smul (-1))
  rw [mass₂_smul] at z
  have eq : (fun y => err f (grad f) v n y + -1 * err (fun y => f y - u y)
      (fun y => grad f y - P y) v n y) = err u P v n := by
    funext y
    simp only [err,dq,diff,directional,dot_sub_left]
    ring
  rw [eq] at z
  exact z.trans (by linarith only [err_bound k hv])

#print axioms err_sub
end FHE.Interior
