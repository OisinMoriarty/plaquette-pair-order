import FH.B86T_Prefix
open Real Filter
noncomputable section
namespace FH.B86T
open FH.HR FH.HI

/-- The H14 recursion needs only an upper bound, and only through j. -/
theorem recur {r R C : ℝ} (hr : 2 ≤ r) (hR : 1 ≤ R) (hc : 0 ≤ C)
    (L : ℕ → ℝ) (h0 : L 0 ≤ C) (j : ℕ)
    (h : ∀ i < j, L (i+1) ≤ L i + C * (R*r^i)^3) :
    L j + C * (R*r^j)^3 ≤ (2*C) * (R*r^j)^(3:ℝ) := by
  have aux : L j ≤ C * (R*r^j)^3 := by
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      exact h0.trans (le_mul_of_one_le_right hc (one_le_pow₀ hR))
    | succ j ih =>
      have hh := ih (fun i hi => h i (by omega))
      have hx := h j (by omega)
      have hr3 : 2 ≤ r^3 := hr.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hx0 : 0 ≤ R*r^j := zero_le_one.trans (hR.trans (radius hR (by linarith) j))
      rw [pow_succ r j, ← mul_assoc R, mul_pow (R*r^j), ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_left hr3 (mul_nonneg hc (pow_nonneg hx0 3))]
  rw [show (R*r^j)^(3:ℝ) = (R*r^j)^3 by norm_cast]
  linarith

/-- Total variations may be obtained by approximation from finite partial sums.
Only the bound by all common upper bounds is needed. -/
def StageBound (C D v r R B A q δ y : ℝ) (k : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (S : Finset ℕ) (f : ℕ → ℝ),
    (∀ j ∈ S, f j ≤ δ * (A * (R*r^j)^q) * exp (B * (R*r^j)^(3:ℝ))) ∧
    (∀ j ∈ S, f j ≤ term C (D+9+k) v r R 0 j) ∧
    y ≤ ∑ j ∈ S, f j + ε

theorem family {d : Local} {Q : Fam} {C D v r B A q μs c Cβ Rm : ℝ}
    {k : ℕ} {e1 : ℝ → ℝ} {L1 : ℝ → ℕ}
    (hr : 1 < r) (hv : 0 < v) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (he : ∀ R, 0 < e1 R)
    (h : ∀ p, Dom d μs c Cβ Rm e1 L1 p → ∀ i n ω s t, 0 ≤ s → s < t → t ≤ 1 →
      t - s ≤ 1/2 → StageBound C D v r p.R₀ B A q (t-s) ((Q p).inc (Q p).Dl i n s t ω) k) :
    H_9 d Q (fun R => dlt C D v r R 0 k) v μs c Cβ (clockC r B) (1/2) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (large C (D+9+k) hv)
  obtain ⟨w,hw⟩ := eventually_atTop.mp (large (budget r*A) q (by norm_num : (0:ℝ) < 3))
  refine ⟨lt_of_lt_of_le (by linarith : 0 < B+1) (le_max_left _ _), by norm_num,
    max Rm (max u w), e1, L1, he, ?_⟩
  intro p hp i n ω s t hs hst ht hδ
  obtain ⟨hm, hu', hw'⟩ := (show Rm ≤ p.R₀ ∧ u ≤ p.R₀ ∧ w ≤ p.R₀ by
    simpa only [max_le_iff] using hp.1)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨S,f,hf,hg,hy⟩ := h p ⟨hm, hp.2⟩ i n ω s t hs hst ht hδ ε hε
  exact hy.trans (add_le_add_right (clock hr hv hc hb (hw _ hw') (hu _ hu') (sub_nonneg.mpr hst.le) S f hf hg) ε)
#print axioms recur
#print axioms family
end FH.B86T
