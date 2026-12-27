/-
Connected items 1 (correction), 7 and 8, and 11 at one fixed support
on one history. The kernel K includes sampled singleton R factors but
not the displayed density columns. The inequalities here are local
in the leg labels, prior to the H8 sum over supports.
-/
import FH.J86S_Load

open FH.HI
noncomputable section
namespace FH.J86S

theorem sum_bound {ι : Type*} (s : Finset ι) (F : ι → ℂ) {M : ℝ}
    (h : ∀ i ∈ s, ‖F i‖ ≤ M) :
    ‖∑ i ∈ s, F i‖ ≤ (s.card : ℝ) * M := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ h

/-- Controls the correction to item 1 without independence and with
both orders of its link-cell labels. -/
theorem quadratic {ι : Type*} (s : Finset ι) (F : ι → ι → ℂ) (g : ι → ℝ)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖F i j‖ ≤ M * (g i * g j)) :
    ‖∑ i ∈ s, ∑ j ∈ s, F i j‖ ≤ (s.card : ℝ) * M * ∑ i ∈ s, g i ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, M * (g i * g j) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => h i hi j hj)
    _ = M * (∑ i ∈ s, g i)^2 := by rw [pow_two, Finset.sum_mul_sum]; simp only [Finset.mul_sum]
    _ ≤ M * ((s.card : ℝ) * ∑ i ∈ s, g i ^ 2) := mul_le_mul_of_nonneg_left cs hm
    _ = _ := by ring

theorem mul_real_norm {x F M : ℝ} {v : ℂ}
    (hx : |x| ≤ F) (hv : ‖v‖ ≤ M) : ‖(x:ℂ) * v‖ ≤ F * M := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hx hv (norm_nonneg _) ((abs_nonneg _).trans hx)

variable {L J : ℕ} [NeZero L] {α : Type*}
    (B : J86.Book L J α) (a : α) {A F : ℝ}
    {f : Link L → HI.Site L → ℝ} {g : Edge L J → ℝ}

/-- Once a row is paid, reverse the incident rows with load_sum. -/
theorem row_bound (R : Edge L J → ℂ) (v : Edge L J → ℝ) {n : ℕ} {C : ℝ}
    (h : ∀ z ∈ legs B a, ‖R z‖ ≤ C * (B.w a ^ n * B.mass a) * v z) :
    ‖∑ z ∈ legs B a, R z‖ ≤ C * load B n a v := by
  unfold load
  rw [← mul_assoc, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

def aa (K : Edge L J → Edge L J → ℂ) :=
  ∑ i ∈ legs B a, ∑ j ∈ legs B a, K i j

/-- Item 1, both R samples are already evaluated in K. -/
theorem aa_bound {K : Edge L J → Edge L J → ℂ}
    (hA : 0 ≤ A) (hk : ∀ i ∈ legs B a, ∀ j ∈ legs B a,
      ‖K i j‖ ≤ A * B.mass a * (g i * g j)) :
    ‖aa B a K‖ ≤ (16 * A) * load B 3 a (fun i => g i ^ 2) := by
  have hm := mul_nonneg hA (B.nonneg a)
  have hs : 0 ≤ ∑ i ∈ legs B a, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (quadratic _ _ _ hm hk).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (legs_card B a) hm) hs).trans ?_
  unfold load
  exact le_of_eq (by ring)

/-- The order of summation anchors the link bearing R. An argument
K i j x uses density column i at x and the singleton R on j. -/
def aav (f : Link L → HI.Site L → ℝ)
    (K : Edge L J → Edge L J → J86.Cell L J → ℂ) :=
  ∑ j ∈ legs B a, ∑ i ∈ legs B a, ∑ x ∈ B.X a, (f i.1 x.1 : ℂ) * K i j x

/-- Item 7. -/
theorem aav_bound {K : Edge L J → Edge L J → J86.Cell L J → ℂ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hg : ∀ z, 0 ≤ g z)
    (hk : ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a,
      ‖K i j x‖ ≤ A * B.mass a * g j) :
    ‖aav B a f K‖ ≤ (128 * A * F) * load B 6 a (fun j => 1 + g j ^ 2) := by
  apply row_bound
  intro j hj
  have hw := B.w_nonneg a
  have hm := B.nonneg a
  have hg' := hg j
  have hv : g j ≤ 1 + g j ^ 2 := by nlinarith [sq_nonneg (g j - 1)]
  calc
    _ ≤ ((legs B a).card : ℝ) * (((B.X a).card : ℝ) * (F * (A * B.mass a * g j))) :=
      sum_bound _ _ fun i hi => sum_bound _ _ fun x hx =>
        mul_real_norm (hf _ _) (hk i hi j hj x hx)
    _ ≤ (16 * B.w a ^ 3) * ((8 * B.w a ^ 3) * (F * (A * B.mass a * (1 + g j ^ 2)))) := by
      gcongr
      · exact legs_card B a
      · exact B.card a
    _ = _ := by ring

/-- Item 8, in the original ordering of the two currents. -/
def aavMirror (f : Link L → HI.Site L → ℝ)
    (K : Edge L J → Edge L J → J86.Cell L J → ℂ) :=
  ∑ i ∈ legs B a, ∑ j ∈ legs B a, ∑ y ∈ B.X a, (f j.1 y.1 : ℂ) * K i j y

theorem aavMirror_bound {K : Edge L J → Edge L J → J86.Cell L J → ℂ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hg : ∀ z, 0 ≤ g z)
    (hk : ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ y ∈ B.X a,
      ‖K i j y‖ ≤ A * B.mass a * g i) :
    ‖aavMirror B a f K‖ ≤ (128 * A * F) * load B 6 a (fun i => 1 + g i ^ 2) :=
  aav_bound B a (K := fun j i y => K i j y) hA hF hf hg
    (fun j hj i hi y hy => hk i hi j hj y hy)

def aavv (f : Link L → HI.Site L → ℝ)
    (K : Edge L J → Edge L J → J86.Cell L J → J86.Cell L J → ℂ) :=
  ∑ i ∈ legs B a, ∑ j ∈ legs B a, ∑ x ∈ B.X a, ∑ y ∈ B.X a,
    (f i.1 x.1 : ℂ) * ((f j.1 y.1 : ℂ) * K i j x y)

/-- Item 11. Charge i via H8. Only j,x,y are then free, so n=9 suffices. -/
theorem aavv_bound {K : Edge L J → Edge L J → J86.Cell L J → J86.Cell L J → ℂ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hk : ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
      ‖K i j x y‖ ≤ A * B.mass a) :
    ‖aavv B a f K‖ ≤ (1024 * A * F^2) * load B 9 a (fun _ => 1) := by
  apply row_bound
  intro i hi
  have hw := B.w_nonneg a
  have hm := B.nonneg a
  calc
    _ ≤ ((legs B a).card : ℝ) * (((B.X a).card : ℝ) * (((B.X a).card : ℝ) *
          (F * (F * (A * B.mass a))))) :=
      sum_bound _ _ fun j hj => sum_bound _ _ fun x hx => sum_bound _ _ fun y hy =>
        mul_real_norm (hf _ _) (mul_real_norm (hf _ _) (hk i hi j hj x hx y hy))
    _ ≤ (16 * B.w a ^ 3) * ((8 * B.w a ^ 3) * ((8 * B.w a ^ 3) *
          (F * (F * (A * B.mass a))))) := by
      gcongr
      · exact legs_card B a
      · exact B.card a
      · exact B.card a
    _ = _ := by ring

end FH.J86S
#print axioms FH.J86S.sum_bound
#print axioms FH.J86S.quadratic
#print axioms FH.J86S.mul_real_norm
#print axioms FH.J86S.row_bound
#print axioms FH.J86S.aa_bound
#print axioms FH.J86S.aav_bound
#print axioms FH.J86S.aavMirror_bound
#print axioms FH.J86S.aavv_bound
