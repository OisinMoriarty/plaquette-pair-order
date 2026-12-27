/- From differences of the concrete scaled cutoff to arbitrary-order
differences of both Fourier multipliers. -/
import FH.Q84S_Symbol

open FH.HI
noncomputable section
namespace FH.Q84.S

/-- Only the smooth scalar cutoff still needs an analytic estimate. -/
def CutBound : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (s : ℝ), 0 < s → s ≤ 1 →
    ∀ (j : Bool) (q : HI.Site L),
      ‖fd (e1 L j) n (fun p => (cut s p : ℂ)) q‖ ≤ C * (2 * Real.pi / L / s)^n

lemma jet_cut (hc : CutBound) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (s t : ℝ),
      0 < s → s ≤ 1 → s/2 ≤ t → t ≤ s → ∀ (j : Bool) (q : HI.Site L),
      Jet (e1 L j) n q (grid L / s) C (fun p => (cut t p : ℂ)) := by
  unfold CutBound at hc
  choose A ha hb using hc
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.range (n+1)) A
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨A m * 2^n, mul_nonneg (ha m) (by positivity), ?_⟩
  intro L _ s t hs hs1 hst hts j q i k hik
  have ht : 0 < t := by linarith
  have hg := grid_pos L
  have hstep : grid L / t ≤ 2 * (grid L / s) := by
    field_simp
    linarith
  have hak := hm k (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ A k * (grid L / t)^k := hb k L t ht (hts.trans hs1) j _
    _ ≤ A m * (2 * (grid L / s))^k :=
        mul_le_mul hak (pow_le_pow_left₀ (by positivity) hstep k) (by positivity) (ha m)
    _ = A m * 2^k * (grid L / s)^k := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ n)) (ha m))
      (by positivity)

/-- Use the same constant for the usual telescoping windows and for the
periodic top band with constant outer factor. -/
lemma jet_window (hc : CutBound) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (top : Bool) (s t : ℝ),
      Band top s t → ∀ (j : Bool) (q : HI.Site L),
      Jet (e1 L j) n q (grid L / s) C (fun p => (window top s t p : ℂ)) := by
  obtain ⟨A, ha, hb⟩ := jet_cut hc n
  refine ⟨1 + A + A, by positivity, ?_⟩
  intro L _ top s t H j q
  obtain ⟨hs, hs1, hst, hts, _⟩ := H
  have hh : 0 ≤ grid L / s := div_nonneg (grid_pos L).le hs.le
  have outer : Jet (e1 L j) n q (grid L / s) (1+A)
      (fun p => ((if top then 1 else cut s p : ℝ) : ℂ)) := by
    cases top with
    | false => exact (hb L s s hs hs1 (by linarith) le_rfl j q).mono hh (by linarith)
    | true =>
      simp only [↓reduceIte, Complex.ofReal_one]
      exact (jet_const hh 1).mono hh (by rw [norm_one]; linarith)
  have inner := hb L s t hs hs1 hst hts j q
  exact (outer.sub inner).congr (fun _ _ => (Complex.ofReal_sub _ _).symm)

lemma amp_nonneg (d : Option Bool) {s : ℝ} (hs : 0 < s) : 0 ≤ amp d s := by
  cases d <;> simp [amp, hs.le]

theorem fine (hc : CutBound) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (top : Bool) (s t : ℝ),
      Band top s t → (n:ℝ) * grid L ≤ s / 16 →
      ∀ (b : Bool) (d : Option Bool) (j : Bool) (q : HI.Site L),
      ‖fd (e1 L j) n (piece top s t b d) q‖ ≤ C * amp d s * (grid L / s)^n := by
  obtain ⟨W, hw, hW⟩ := jet_window hc n
  have hn := symbolCost_nonneg n
  refine ⟨2^n * W * symbolCost n, by positivity, ?_⟩
  intro L _ top s t H hsmall b d j q
  have hs := H.1
  have ha := amp_nonneg d hs
  have hg := grid_pos L
  by_cases hz : fd (e1 L j) n (piece top s t b d) q = 0
  · rw [hz, norm_zero]
    positivity
  have hden := jet_normalized hs H.2.1 (stencil_region H hsmall hz) b d
  have hjet := (hW L top s t H j q).mul hden (by positivity) hw hn
  rw [piece_eq hs, fd_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hjet.bound ha).trans (le_of_eq (by ring))

/-- The estimate for all meshes. When the stencil is long compared with the
band radius, the scaled step to the n-th power absorbs the crude 2^n bound. -/
theorem smoothBands_of_cut (hc : CutBound) : SmoothBands := by
  intro n
  obtain ⟨A, ha, hA⟩ := fine hc 0
  obtain ⟨C, hc0, hC⟩ := fine hc n
  refine ⟨C + 2^n * A * (16 * (n:ℝ))^n, by positivity, ?_⟩
  intro L _ top s t H b d j q
  have hs := H.1
  have hα := amp_nonneg d hs
  have hg := grid_pos L
  change _ ≤ _ * amp d s * (grid L / s)^n
  by_cases hsmall : (n:ℝ) * grid L ≤ s / 16
  · refine (hC L top s t H hsmall b d j q).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hα) (by positivity)
  have hzero : ∀ y : HI.Site L, ‖piece top s t b d y‖ ≤ A * amp d s := fun y => by
    simpa only [fd, pow_zero, mul_one] using
      hA L top s t H (by rw [Nat.cast_zero, zero_mul]; positivity) b d j y
  have hbig : 1 ≤ (16 * (n:ℝ)) * (grid L / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs]
    push_neg at hsmall
    linarith
  calc
    _ ≤ 2^n * (A * amp d s) := fd_coarse hzero (e1 L j) n q
    _ ≤ 2^n * (A * amp d s) * ((16 * (n:ℝ)) * (grid L / s))^n :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbig)
    _ = (2^n * A * (16 * (n:ℝ))^n) * amp d s * (grid L / s)^n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc0) hα) (by positivity)

end FH.Q84.S
#print axioms FH.Q84.S.jet_window
#print axioms FH.Q84.S.fine
#print axioms FH.Q84.S.smoothBands_of_cut
