/-
FH.E9_Pick. Dominated approximation and Morrey for the continuous representative.
-/
import FH.E9_Pass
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

theorem box_ne (hr : 0 < R) (x : V) : volume (Qs R x) ≠ 0 := by
  intro k
  have z := box_vol x hr
  rw [Measure.real,k,ENNReal.toReal_zero] at z
  exact (show 0 < 8*R^3 by positivity).ne z

theorem pick (hr : 0 < R) (a : Approx₂ (Qs R x) φ u P Y)
    (u₀ : W12 (Qs R x) u P) (p : Jac (Qs R x) P Y) :
    ∃ f ψ, Pass (Qs R x) ψ f P Y := by
  obtain ⟨m,b,t,i,h,z⟩ := a.loss.envelope
  have l := z.mono fun y hy => err₂t_lim (φ:=fun n => φ (m n)) hy
  obtain ⟨y,hy,k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (box_ne hr x) l
  have s := fun n => a.sm (m n)
  have q := a.grad₄.lim
  have d := smooth_cauchy s q (a.grad₄.loss.tend.comp t) hy k.1
  obtain ⟨f,c,w⟩ := uniform_rep s d (meas_Qs _ _) u₀ (l.mono fun _ j => j.1)
  refine ⟨f,fun n => φ (m n),s,w,c,q,p,l.mono fun _ j => j.2,
    fun y => 8*(b y+fourth P y)+2*hh (Y y),
    ((i.add q.int).const_mul 8).add (p.ihh.const_mul 2),?_⟩
  filter_upwards [h] with y hy n using err_dom (hy n)

theorem local_pass (h : W12 (Qs R x) u P) (p : Jac (Qs R x) P Y) (hs : 0 < s) (a : s < R) :
    ∃ f φ, Pass (Qs s x) φ f P Y := by
  obtain ⟨φ,l⟩ := approx₂ a h p
  have e := box_sub a.le x
  exact pick hs l (h.mono (meas_Qs _ _) e) (fun i => (p i).mono (meas_Qs _ _) e)

theorem Pass.mass (h : Pass U φ u P Y) (e : W ⊆ U) :
    Tendsto (fun n => en₄ W (grad (φ n))) atTop (𝓝 (en₄ W P)) := by
  obtain ⟨b,i,k⟩ := h.dom
  refine tendsto_integral_of_dominated_convergence b
    (fun n => (fourth_cont (grad_cont' (h.sm n))).aestronglyMeasurable)
    (i.mono_set e) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset e k] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (fourth_pos _ _)]
    exact (le_add_of_nonneg_right (hh_nn _)).trans (hy n)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset e h.ae] with y hy
    exact ((sq_cont.tendsto _).comp hy.1).pow 2

theorem Pass.morrey (h : Pass U φ u P Y) : Morrey U u P := by
  intro s x e y z hy hz
  exact le_of_tendsto_of_tendsto
    (((h.close.tendsto_at (e hy)).sub (h.close.tendsto_at (e hz))).pow 4)
    ((h.mass e).const_mul _) (Eventually.of_forall fun n =>
      smooth_morrey (h.sm n) U e hy hz)

#print axioms local_pass
#print axioms Pass.morrey
end FHE.Interior
