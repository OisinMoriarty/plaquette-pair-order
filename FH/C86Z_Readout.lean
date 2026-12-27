/-
H.8(a). Time samples, differences, bins and bounded measurable time
directions. These act linearly on interval-integrable charge paths. The
site sum is taken before or after this operation with the same result.
-/
import FH.C86Z_Events

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory Filter

variable {T : Type} {J : ℕ}

/-- One finite collection of time coordinates. Integration is with
respect to rescaled time. No normalization by the number of coordinates. -/
structure Readout (J : ℕ) (T : Type) where
  read : T → (ℝ → ℝ) → ℂ
  congr : ∀ t f g, (∀ u : ℝ, 0 ≤ u → u ≤ J → f u = g u) → read t f = read t g
  zero : ∀ t, read t 0 = 0
  add : ∀ t f g, IntervalIntegrable f volume 0 J → IntervalIntegrable g volume 0 J →
    read t (fun u => f u + g u) = read t f + read t g

namespace Readout

/-- Integer times and both endpoints are allowed. -/
def sample (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Readout J T where
  read t f := f (u t)
  congr t _ _ h := congrArg Complex.ofReal (h _ (hu t).1 (hu t).2)
  zero _ := Complex.ofReal_zero
  add _ _ _ _ _ := Complex.ofReal_add _ _

def difference (s t : T → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ J)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ J) : Readout J T where
  read i f := ((f (t i) - f (s i) : ℝ) : ℂ)
  congr i _ _ h := by rw [h _ (ht i).1 (ht i).2, h _ (hs i).1 (hs i).2]
  zero _ := by simp
  add _ _ _ _ _ := by push_cast; ring

def bins (s t : T → ℝ) (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i)
    (ht : ∀ i, t i ≤ J) : Readout J T where
  read i f := ((∫ u in s i..t i, f u : ℝ) : ℂ)
  congr i f g h := by
    apply congrArg Complex.ofReal
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (hst i)]
    exact fun u hu => h u ((hs i).trans hu.1) (hu.2.trans (ht i))
  zero _ := by simp
  add i f g hf hg := by
    have sub : Set.uIcc (s i) (t i) ⊆ Set.uIcc (0 : ℝ) J := by
      rw [Set.uIcc_of_le (hst i), Set.uIcc_of_le (Nat.cast_nonneg J)]
      exact Set.Icc_subset_Icc (hs i) (ht i)
    rw [intervalIntegral.integral_add (hf.mono_set sub) (hg.mono_set sub), Complex.ofReal_add]

theorem integrable_test {f φ : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 J)
    (hm : Measurable φ) {B : ℝ} (hb : ∀ u ∈ Set.Icc (0 : ℝ) J, |φ u| ≤ B) :
    IntervalIntegrable (fun u => f u * φ u) volume 0 J := by
  refine (hf.mul_const B).mono_fun
    (hf.def'.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  rw [Set.uIoc_of_le (Nat.cast_nonneg J)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul, norm_mul, Real.norm_eq_abs (φ u), Real.norm_eq_abs B]
  exact mul_le_mul_of_nonneg_left ((hb u ⟨hu.1.le,hu.2⟩).trans (le_abs_self B)) (norm_nonneg _)

/-- Finite families of arbitrary bounded measurable directions. Taking
both real and imaginary parts covers complex shifts by linear combination. -/
def tests (φ : T → ℝ → ℝ) (hm : ∀ t, Measurable (φ t)) (B : T → ℝ)
    (hb : ∀ t u, u ∈ Set.Icc (0 : ℝ) J → |φ t u| ≤ B t) : Readout J T where
  read t f := ((∫ u in (0 : ℝ)..J, f u * φ t u : ℝ) : ℂ)
  congr t f g h := by
    apply congrArg Complex.ofReal
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (Nat.cast_nonneg J)]
    intro u hu
    exact congrArg (· * φ t u) (h u hu.1 hu.2)
  zero _ := by simp
  add t f g hf hg := by
    simp only [add_mul, intervalIntegral.integral_add (integrable_test hf (hm t) (hb t))
      (integrable_test hg (hm t) (hb t)), Complex.ofReal_add]

theorem sum_int {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 J) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 0 J := by
  rw [show (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, f i from
    funext fun u => (Finset.sum_apply _ _ _).symm]
  exact IntervalIntegrable.sum s h

theorem sum {ι : Type*} (L : Readout J T) (t : T) {s : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 J) :
    L.read t (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, L.read t (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact L.zero t
  | @insert i s hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem (s := s) hj)
    have hsum : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume 0 J := by
      exact sum_int hs
    simp only [Finset.sum_insert hi]
    rw [L.add _ _ _ (h i (Finset.mem_insert_self _ _)) hsum, ih hs]

end Readout

#print axioms Readout.sample
#print axioms Readout.difference
#print axioms Readout.bins
#print axioms Readout.integrable_test
#print axioms Readout.tests
#print axioms Readout.sum_int
#print axioms Readout.sum
end FH.C86Z
