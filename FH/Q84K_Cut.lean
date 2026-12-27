/- Arbitrary differences of the actual smooth cutoff, with a separate
   elementary estimate for coarse grids. -/
import FH.Q84K_RealStep
import FH.Q84D_Lift
import FH.Q84S_Stencil

open FH.HI
noncomputable section
namespace FH.Q84

/-- Comparison between differences taken on different additive domains. -/
lemma fd_transport {G H : Type*} [AddMonoid G] [AddMonoid H]
    {x v : G} {y w : H} {f : G → ℂ} {g : H → ℂ} {n : ℕ}
    (he : ∀ i : ℕ, i ≤ n → f (x + i • v) = g (y + i • w)) :
    fd v n f x = fd w n g y := by
  induction n generalizing x y with
  | zero => simpa only [zero_smul, add_zero] using he 0 le_rfl
  | succ n ih =>
    rw [S.fd_succ, S.fd_succ]
    refine congrArg₂ (· - ·) (ih fun i hi => ?_) (ih fun i hi => he i (by omega))
    rw [add_assoc, add_assoc, ← succ_nsmul', ← succ_nsmul']
    exact he (i+1) (by omega)

variable {L : ℕ} [NeZero L]

lemma fd_cut_short {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (j : Bool) (q : HI.Site L)
    (n : ℕ) (hn : (n : ℝ) * (2 * Real.pi / L) ≤ 1) :
    fd (e1 L j) n (fun p => (cut s p : ℂ)) q =
    cutC (pj q (!j) / s) * fd (2 * Real.pi / L / s) n cutC (pj q j / s) := by
  rw [← S.fd_const_mul]
  apply fd_transport
  intro i hi
  have hi' : (i : ℝ) * (2 * Real.pi / L) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)).trans hn
  rw [cut_lift s hs hs1 j q i hi', Complex.ofReal_mul, nsmul_eq_mul]
  rfl

omit [NeZero L] in
lemma cut_norm_le (s : ℝ) (q : HI.Site L) : ‖(cut s q : ℂ)‖ ≤ 1 := by
  have h := HY.prof_ok.range (pj q false / s, pj q true / s)
  rw [cut, Complex.norm_real, Real.norm_of_nonneg h.1]
  exact h.2

/-- The scale constant is uniform through the zero mode, the seam and the
    transition between short and coarse stencils. -/
theorem cut_bound :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (j : Bool) (q : HI.Site L),
      ‖fd (e1 L j) n (fun p => (cut s p : ℂ)) q‖ ≤ C * (2 * Real.pi / L / s)^n := by
  intro n
  obtain ⟨A, hA, h⟩ := cutC_bound n
  refine ⟨max A ((2 * (n:ℝ))^n), by positivity, fun L _ s hs hs1 j q => ?_⟩
  have hL : 0 < (L:ℝ) := Lpos
  have hg : 0 < 2 * Real.pi / L := by positivity
  rcases le_total ((n:ℝ) * (2 * Real.pi / L)) 1 with hn|hn
  · rw [fd_cut_short hs hs1 j q n hn, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (cutC_le _)).trans ?_
    exact (h _ (by positivity) _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hg' : 2 * Real.pi / L ≤ 2 * Real.pi / L / s := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right hg.le hs1
    have hk : (2:ℝ) ≤ 2 * (n:ℝ) * (2 * Real.pi / L / s) := by
      have hh := hn.trans (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _))
      linarith
    refine (S.fd_coarse (cut_norm_le s) (e1 L j) n q).trans ?_
    rw [mul_one]
    refine (pow_le_pow_left₀ (by norm_num) hk n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end FH.Q84

#print axioms FH.Q84.fd_cut_short
#print axioms FH.Q84.cut_bound
