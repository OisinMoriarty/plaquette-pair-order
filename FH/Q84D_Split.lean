/- H.11. Exact cutoff endpoint and a finite dyadic telescoping lemma. -/
import FH.Q84D_Count

open FH.HI
noncomputable section
namespace FH.Q84
variable {L : ℕ} [NeZero L] {a : ℝ}

/-- A positive radius representing the actual grid cutoff. Clipping the grid spacing
at 1 handles short periods. At equality with the spacing the profile vanishes on
the first nonzero shell, so the strict switch in HI.lam causes no missing mode. -/
theorem grid_endpoint (L : ℕ) [NeZero L] (ha : a ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ a ≤ e ∧ e ≤ 1 ∧ ∀ q : HI.Site L, lam HY.prof a q = cut e q := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hg : 0 < 2 * Real.pi / L := by have := Real.pi_pos; positivity
  let e := max a (min 1 (2 * Real.pi / L))
  have he : 0 < e := lt_of_lt_of_le (lt_min one_pos hg) (le_max_right _ _)
  refine ⟨e, he, le_max_left _ _, max_le ha (min_le_left _ _), fun q => ?_⟩
  by_cases hz : q = 0
  · rw [lam, if_pos hz]
    exact (cut_one he (by rw [(pinf_eq_zero q).mpr hz]; positivity : pinf q ≤ e / 2)).symm
  rw [lam, if_neg hz]
  by_cases h : a < 2 * Real.pi / L
  · rw [if_pos h]
    have hsmall : e ≤ 2 * Real.pi / L := max_le h.le (min_le_right _ _)
    exact (cut_zero he (hsmall.trans (pinf_grid (HX.Pm.pinf_p hz)))).symm
  · have heq : e = a := max_eq_left ((min_le_right _ _).trans (le_of_not_gt h))
    rw [if_neg h, heq]
    rfl

/-- Insert an intermediate radius into a window. No comparability is needed for
this identity. The first window may use the constant outer cutoff. -/
lemma four_piece_split (top : Bool) (s t e : ℝ) (b : Bool) (d : Option Bool)
    (y : HI.Site L) :
    four (piece top s e b d) y =
      four (piece top s t b d) y + four (piece false t e b d) y := by
  have hw (q : HI.Site L) : window top s e q = window top s t q + window false t e q := by
    simp only [window, Bool.false_eq_true, if_false]
    ring
  simp only [four, piece, hw, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add]

/-- Sum band estimates controlled by a nonnegative function W. Starting from
the constant outer cutoff, halve until reaching the endpoint in one last
comparable step. Only radii s ≥ a are used. -/
theorem four_telescope (ha : a ≤ 1) (b : Bool) (d : Option Bool) (y : HI.Site L)
    (W : ℝ → ℝ) (hW : ∀ s, 0 < s → 0 ≤ W s)
    (hb : ∀ (top : Bool) (s t : ℝ), Band top s t → a ≤ s →
      ‖four (piece top s t b d) y‖ ≤ W s - W (s / 2)) :
    ‖four (full a b d) y‖ ≤ W 1 := by
  obtain ⟨e, he, hae, he1, hl⟩ := grid_endpoint L ha
  have hf : (full a b d : HI.Site L → ℂ) = piece true 1 e b d := by
    funext q
    rw [full, hl, piece]
    rfl
  have aux : ∀ n : ℕ, ∀ (top : Bool) (s : ℝ), e ≤ s → s ≤ 1 → (top = true → s = 1) →
      s * (1 / 2 : ℝ)^n ≤ e → ‖four (piece top s e b d) y‖ ≤ W s := by
    intro n
    induction n with
    | zero =>
      intro top s hes hs1 ht hn
      have hs := he.trans_le hes
      rw [pow_zero, mul_one] at hn
      exact (hb top s e ⟨hs, hs1, by linarith, hes, ht⟩ (hae.trans hes)).trans
        (sub_le_self _ (hW _ (by positivity)))
    | succ n ih =>
      intro top s hes hs1 ht hn
      have hs := he.trans_le hes
      by_cases h : s / 2 ≤ e
      · exact (hb top s e ⟨hs, hs1, h, hes, ht⟩ (hae.trans hes)).trans
          (sub_le_self _ (hW _ (by positivity)))
      · have hhalf : e ≤ s / 2 := le_of_not_ge h
        have hn' : s / 2 * (1 / 2 : ℝ)^n ≤ e := by
          rw [pow_succ'] at hn
          exact le_trans (le_of_eq (by ring)) hn
        rw [four_piece_split top s (s / 2) e]
        refine (norm_add_le _ _).trans ?_
        refine le_trans (add_le_add
          (hb top s (s / 2) ⟨hs, hs1, le_rfl, by linarith, ht⟩ (hae.trans hes))
          (ih false (s / 2) hhalf (by linarith) (by simp) hn')) ?_
        rw [sub_add_cancel]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 / 2 : ℝ) < 1)
  rw [hf]
  exact aux n true 1 he1 le_rfl (fun _ => rfl) (by rw [one_mul]; exact hn.le)

end FH.Q84
#print axioms FH.Q84.grid_endpoint
#print axioms FH.Q84.four_piece_split
#print axioms FH.Q84.four_telescope
