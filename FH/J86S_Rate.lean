/-
H19 (i), (ii) and (iv), with the actual oriented link at the l probe
and with the two density placements in (ii) both counted.
-/
import FH.J86S_Pairs

open FH.HI
noncomputable section
namespace FH.J86S

variable {L J : ℕ} [NeZero L] {α : Type*}
  (B : J86.Book L J α) (a : α) {A F : ℝ}
  {f : Link L → HI.Site L → ℝ} {g : Edge L J → ℝ}

def rate (K : Edge L J → ℂ) :=
  ∑ i ∈ legs B a, K i

/-- H19 (i) with K the already sampled midpoint-square contraction
against a signed correction. -/
theorem rate_bound {K : Edge L J → ℂ}
    (hk : ∀ i ∈ legs B a, ‖K i‖ ≤ A * B.mass a * g i ^ 2) :
    ‖rate B a K‖ ≤ A * load B 0 a (fun i => g i ^ 2) := by
  apply row_bound
  intro i hi
  simpa only [pow_zero,one_mul] using hk i hi

def lv (f : Link L → HI.Site L → ℝ) (K : Edge L J → J86.Cell L J → ℂ) :=
  ∑ i ∈ legs B a, ∑ x ∈ B.X a, (2:ℂ) * ((f i.1 x.1 : ℂ) * K i x)

/-- H19 (ii). The scalar 2 is present before taking absolute values. -/
theorem lv_bound {K : Edge L J → J86.Cell L J → ℂ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hg : ∀ z, 0 ≤ g z)
    (hk : ∀ i ∈ legs B a, ∀ x ∈ B.X a, ‖K i x‖ ≤ A * B.mass a * g i) :
    ‖lv B a f K‖ ≤ (16 * A * F) * load B 3 a (fun i => 1 + g i ^ 2) := by
  apply row_bound
  intro i hi
  have hw := B.w_nonneg a
  have hm := B.nonneg a
  have hg' := hg i
  have hv : g i ≤ 1 + g i ^ 2 := by nlinarith [sq_nonneg (g i - 1)]
  calc
    _ ≤ ((B.X a).card : ℝ) * (2 * (F * (A * B.mass a * g i))) := by
      refine sum_bound _ _ fun x hx => ?_
      rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (mul_real_norm (hf _ _) (hk i hi x hx)) (by norm_num)
    _ ≤ (8 * B.w a ^ 3) * (2 * (F * (A * B.mass a * (1 + g i ^ 2)))) := by
      gcongr
      exact B.card a
    _ = _ := by ring

def lvv (f : Link L → HI.Site L → ℝ)
    (K : Edge L J → J86.Cell L J → J86.Cell L J → ℂ) :=
  ∑ i ∈ legs B a, ∑ x ∈ B.X a, ∑ y ∈ B.X a,
    (f i.1 x.1 : ℂ) * ((f i.1 y.1 : ℂ) * K i x y)

/-- H19 (iv), with both density columns at the l-probe's link. -/
theorem lvv_bound {K : Edge L J → J86.Cell L J → J86.Cell L J → ℂ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hk : ∀ i ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
      ‖K i x y‖ ≤ A * B.mass a) :
    ‖lvv B a f K‖ ≤ (64 * A * F^2) * load B 6 a (fun _ => 1) := by
  apply row_bound
  intro i hi
  have hw := B.w_nonneg a
  have hm := B.nonneg a
  calc
    _ ≤ ((B.X a).card : ℝ) * (((B.X a).card : ℝ) * (F * (F * (A * B.mass a)))) :=
      sum_bound _ _ fun x hx => sum_bound _ _ fun y hy =>
        mul_real_norm (hf _ _) (mul_real_norm (hf _ _) (hk i hi x hx y hy))
    _ ≤ (8 * B.w a ^ 3) * ((8 * B.w a ^ 3) * (F * (F * (A * B.mass a)))) := by
      gcongr
      · exact B.card a
      · exact B.card a
    _ = _ := by ring

end FH.J86S
#print axioms FH.J86S.rate_bound
#print axioms FH.J86S.lv_bound
#print axioms FH.J86S.lvv_bound
