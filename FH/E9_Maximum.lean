/-
FH.E9_Maximum. Positive increments must reach every intermediate annulus.
-/
import FH.E9_Force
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

theorem shell_positive (hr : ρ < s) (hs : s < R)
    (h : W12 (Qs R x) u P) (c : ContinuousOn u (Qs R x))
    (j : L2v (Qs R x) J) (d : DivFree (Qs R x) J)
    (ht : 0 < t) (m : ∀ y, t*sq (P y) ≤ dot (J y) (P y))
    (hy : y ∈ Qs ρ x) (k : 0 < u y) :
    ∃ z ∈ Qs s x, z ∉ Qs ρ x ∧ 0 < u z := by
  by_contra! g
  obtain ⟨r,a,b⟩ := exists_between hs
  have e := box_sub b.le x
  have w := weak_step b h
  have f := cutoff_test hr x
  have m₁ := Balance.cut a f w (j.mono e) (d.mono (meas_Qs R x) e)
  have pos := (dist_nonneg.trans_lt (box_mem.mp hy)).trans hr
  have ct : ContinuousOn (fun z => step (u z)) (Qs s x) :=
    step_sm.continuous.comp_continuousOn (c.mono (box_sub hs.le x))
  have z : ∀ z ∈ Qs s x,
      cutgrad (cutoff ρ s x) (fun y => step (u y)) (fun y => deriv step (u y) • P y) z =
      (cutoff ρ s x z * deriv step (u z)) • P z := by
    intro z hz
    rw [cutgrad,mul_smul]
    by_cases p : z ∈ Qs ρ x
    · rw [cutoff_flat hr p,smul_zero,add_zero]
    · rw [show step (u z) = 0 from Real.smoothTransition.zero_of_nonpos (g z hz p),zero_smul,add_zero]
  have q := cut_zero a pos f w ct
    (m₁.forces (meas_Qs s x) (fun z' hz => by
      rw [z z' hz]
      exact strict_forces ht (m z') (mul_nonneg (cutoff_nn _ _ _ _) (step_nonneg _))))
    y (box_sub hr.le x hy)
  rw [cutoff_one hr hy,one_mul] at q
  exact (Real.smoothTransition.pos_of_pos k).ne' q

theorem move_cont (c : ContinuousOn u (Qs R x)) (h : ‖v‖+s ≤ R) :
    ContinuousOn (diff u v) (Qs s x) := by
  have e : s ≤ R := by linarith only [h,norm_nonneg v]
  exact (c.comp (continuous_id.add continuous_const).continuousOn
    (fun y hy => move_sub h x (show y+v ∈ Qs s (x+v) by
      rw [box_mem,dist_add_right];exact box_mem.mp hy))).sub (c.mono (box_sub e x))

theorem pushes (hr : ρ < s) (hs : ‖v‖ + s < R)
    (h : Solution (Qs R x) A u P) (a : Law C F A t L) (b : ContinuousOn u (Qs R x))
    (hy : y ∈ Qs ρ x) (k : c < diff u v y) :
    ∃ z ∈ Qs s x, z ∉ Qs ρ x ∧ c < diff u v z := by
  obtain ⟨r,rs,hi⟩ := exists_between (show s < R-‖v‖ by linarith)
  have e : ‖v‖+r ≤ R := by linarith
  obtain ⟨w,j,d⟩ := h.delta a e
  have u₁ : W12 (Qs r x) (fun z => diff u v z-c) (deltaV P v) := by
    simpa only [sub_zero] using w.minus (const_pair c r x)
  obtain ⟨z,hz,h₀,h₁⟩ := shell_positive hr rs u₁
    ((move_cont b e).sub continuousOn_const) j d (mul_pos (by norm_num) a.pos)
    (fun z => a.strict (P (z+v)) (P z)) hy (sub_pos.mpr k)
  exact ⟨z,hz,h₀,sub_pos.mp h₁⟩

#print axioms pushes
end FHE.Interior
