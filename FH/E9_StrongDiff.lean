/-
FH.E9_StrongDiff. Strong interior convergence of directional difference quotients of weak functions.
-/
import FH.E9_Residual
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

theorem VTwo.minus (h : VTwo U S P) (k : VTwo U T J) :
    VTwo U (fun n x => S n x - T n x) (fun x => P x - J x) :=
  fun i => (h i).sub (k i)

theorem VTwo.dist (h : VTwo U S P) :
    Tendsto (fun n => en U (fun y => S n y - P y)) atTop (𝓝 0) := by
  have a := (h.minus (VTwo.const h.lim)).energy
  have b : en U (fun y => P y - P y) = 0 := by simp [en,sq_zero']
  rw [b] at a
  exact a

theorem w_dq (h : W12 (Qs R x) u P) (hs : s < R) (v : V) :
    Tendsto (fun n => mass₂ (Qs s x) (err u P v n)) atTop (𝓝 0) := by
  obtain ⟨r,sr,rr⟩ := exists_between hs
  obtain ⟨φ,g,_,k⟩ := approximation rr h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have b := k.dist.const_mul (4*sq v)
  rw [mul_zero] at b
  obtain ⟨m,hm⟩ := (b.eventually (gt_mem_nhds (by positivity : 0 < ε/4))).exists
  have a := (smooth_quot (g m) v s x).tv
  filter_upwards [tick_small v (sub_pos.mpr sr),a.eventually (gt_mem_nhds
    (by positivity : 0 < ε/4))] with n hn gn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nn₂ _ _)]
  have e := err_sub (h.mono (meas_Qs R x) (box_sub rr.le x)) (g m)
    (show ‖tick n • v‖ + s < r by linarith)
  change mass₂ (Qs s x) (err (φ m) (grad (φ m)) v n) < ε/4 at gn
  exact e.trans_lt (by linarith only [hm,gn])

structure Vanish (U : Set V) (φ : ℕ → V → ℝ) : Prop where
  nonneg : ∀ n y, 0 ≤ φ n y
  integrable : ∀ᶠ n in atTop, IntegrableOn (φ n) U
  tend : Tendsto (fun n => ∫ y in U, φ n y) atTop (𝓝 0)

theorem vanish_dq (h : W12 (Qs R x) u P) (hs : s < R) (v : V) :
    Vanish (Qs s x) (fun n y => (err u P v n y)^2) := by
  refine ⟨fun _ _ => sq_nonneg _,?_,w_dq h hs v⟩
  filter_upwards [tick_small v (sub_pos.mpr hs)] with n hn
  exact (err₂ h (show ‖tick n • v‖ + s ≤ R by linarith)).isq

theorem Vanish.add (a : Vanish U φ) (b : Vanish U ψ) :
    Vanish U (fun n y => φ n y + ψ n y) := by
  refine ⟨fun n y => add_nonneg (a.nonneg n y) (b.nonneg n y),?_,?_⟩
  · filter_upwards [a.integrable,b.integrable] with n h k using h.add k
  · have z := a.tend.add b.tend
    rw [zero_add] at z
    apply z.congr'
    filter_upwards [a.integrable,b.integrable] with n h k using (integral_add h k).symm

#print axioms w_dq
end FHE.Interior
