/-
FH.E9_Uniform. Fourth-power convergence and one anchor give uniform convergence.
-/
import FH.E9_ErrorTwo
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
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

theorem en₄_diff (a : L4v U P) (b : L4v U J) (h : L4v U G) :
    en₄ U (fun y => P y-J y) ≤
      8*(en₄ U (fun y => P y-G y) + en₄ U (fun y => J y-G y)) := by
  have p := (a.sub h).int
  have q := (b.sub h).int
  unfold en₄
  rw [← integral_add p q,←integral_const_mul]
  refine integral_mono (a.sub b).int ((p.add q).const_mul 8) fun y => ?_
  simpa only [← sub_eq_add_neg,sq_neg',sub_sub_sub_cancel_right] using
    quad_four (P y-G y) (-(J y-G y))

theorem smooth_uc (hf : Smooth f) (hg : Smooth g) (hp : L4v (Qs R x) P)
    (hy : y ∈ Qs R x) (hz : z ∈ Qs R x) (c : ℝ) :
    (f y-g y)^4 ≤
      64*((f z-c)^4+18874368*R*en₄ (Qs R x) (fun v => grad f v-P v)) +
      64*((g z-c)^4+18874368*R*en₄ (Qs R x) (fun v => grad g v-P v)) := by
  have hr := dist_nonneg.trans_lt (box_mem.mp hy)
  have h := smooth_morrey (f:=fun v => f v-g v) (hf.sub hg) (Qs R x) Set.Subset.rfl hy hz
  rw [show grad (fun v => f v-g v) = fun v => grad f v-grad g v from
    funext (grad_minus hf hg)] at h
  have a := h.trans (mul_le_mul_of_nonneg_left
    (en₄_diff (cont_L4v (grad_cont' hf) _ _) (cont_L4v (grad_cont' hg) _ _) hp)
    (by positivity))
  have b := four_add (f z-c) (-(g z-c))
  rw [←sub_eq_add_neg,sub_sub_sub_cancel_right,show (-(g z-c))^4 = (g z-c)^4 by ring] at b
  have d := four_add (f y-g y-(f z-g z)) (f z-g z)
  rw [sub_add_cancel] at d
  linarith only [a,b,d]

theorem smooth_cauchy (h : ∀ n, Smooth (φ n)) (hp : L4v (Qs R x) P)
    (k : Tendsto (fun n => en₄ (Qs R x) (fun v => grad (φ n) v-P v)) atTop (𝓝 0))
    (hz : z ∈ Qs R x) (d : Tendsto (fun n => φ n z) atTop (𝓝 c)) :
    UniformCauchySeqOn φ atTop (Qs R x) := by
  have e := (((d.sub_const c).pow 4).add (k.const_mul (18874368*R))).const_mul 64
  rw [sub_self,zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero,mul_zero] at e
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  obtain ⟨N,a⟩ := eventually_atTop.1 (e.eventually (gt_mem_nhds (by positivity : 0 < ε^4/2)))
  refine ⟨N,fun i hi j hj y hy => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ 4 he.le
  rw [show |φ i y-φ j y|^4 = (φ i y-φ j y)^4 from (Even.pow_abs (by decide : Even 4) _)]
  exact (smooth_uc (h i) (h j) hp hy hz c).trans_lt (by linarith only [a i hi,a j hj])

#print axioms smooth_cauchy
end FHE.Interior
