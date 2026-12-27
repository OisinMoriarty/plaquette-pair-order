/-
H.8(a). Closure of the slot identities. All integral and series
interchanges carry componentwise integrability or summability.
-/
import FH.C86Z_Split

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot MeasureTheory

variable {α X : Type} {ι Ω : Type*} [Fintype X] {v : X → α}
  {q : ℂ} {A B : Jet α}

theorem Cov.zero (v : X → α) (q : ℂ) : Cov v q 0 := by
  intro u i _
  simp

theorem ZeroSum.base (v : X → α) (z : ℂ) : ZeroSum v (Jet.base z) := by
  intro u i _
  rw [zero_mul]
  apply Finset.sum_eq_zero
  intro x _
  have hn : update u i (some (v x)) ≠ vacant := by
    intro h
    simpa [vacant] using congrFun h i
  simp [hn]

theorem ZeroSum.one (v : X → α) : ZeroSum v 1 := ZeroSum.base v 1

theorem Cov.add (ha : Cov v q A) (hb : Cov v q B) : Cov v q (A + B) := by
  intro u i h
  simp only [Jet.add_cf, Finset.sum_add_distrib, ha u i h, hb u i h, mul_add]

theorem Cov.neg (ha : Cov v q A) : Cov v q (-A) := by
  intro u i h
  simp only [Jet.neg_cf, Finset.sum_neg_distrib, ha u i h, mul_neg]

theorem Cov.sub (ha : Cov v q A) (hb : Cov v q B) : Cov v q (A - B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Cov.sum {s : Finset ι} {f : ι → Jet α} (h : ∀ j ∈ s, Cov v q (f j)) :
    Cov v q (∑ j ∈ s, f j) := by
  intro u i hi
  simp only [Jet.sum_cf]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => h j hj u i hi

section finite
variable [Fintype α]

theorem Cov.scale (z : ℂ) (ha : Cov v q A) : Cov v q (Jet.base z * A) := by
  simpa only [zero_add] using Cov.mul (ZeroSum.base v z) ha

theorem Cov.prod {s : Finset ι} {f : ι → Jet α} {c : ι → ℂ}
    (h : ∀ j ∈ s, Cov v (c j) (f j)) :
    Cov v (∑ j ∈ s, c j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact ZeroSum.one v
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem ZeroSum.prod {s : Finset ι} {f : ι → Jet α}
    (h : ∀ j ∈ s, ZeroSum v (f j)) :
    ZeroSum v (∏ j ∈ s, f j) := by
  simpa only [Finset.sum_const_zero] using Cov.prod (c := fun _ => 0) h

theorem ZeroSum.pow (ha : ZeroSum v A) (n : ℕ) : ZeroSum v (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ZeroSum.one v
  | succ n ih => rw [pow_succ]; exact ZeroSum.mul ih ha

end finite

/-- Coefficientwise sum over labels, including the countable potentials of C. -/
def sumJ (f : ι → Jet α) : Jet α := fun u => ∑' j, f j u

def Summ (f : ι → Jet α) : Prop := ∀ u : Slot α, Summable fun j => f j u

theorem Cov.tsum {f : ι → Jet α} (hs : Summ f) (h : ∀ j, Cov v q (f j)) :
    Cov v q (sumJ f) := by
  intro u i hi
  unfold sumJ
  rw [← Summable.tsum_finsetSum (f := fun x j => f j (update u i (some (v x))))
        (fun _ _ => hs _), ← (hs u).tsum_mul_left]
  exact tsum_congr fun j => h j u i hi

section integration
variable [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet α}

/-- Coefficientwise Bochner integral over any positive measure. -/
def intJ (μ : Measure Ω) (f : Ω → Jet α) : Jet α := fun u => ∫ ω, f ω u ∂μ

def IntJ (μ : Measure Ω) (f : Ω → Jet α) : Prop :=
  ∀ u : Slot α, Integrable (fun ω => f ω u) μ

theorem Cov.integral (hi : IntJ μ f) (h : ∀ᵐ ω ∂μ, Cov v q (f ω)) :
    Cov v q (intJ μ f) := by
  intro u i hu
  unfold intJ
  rw [← integral_finset_sum _ (f := fun x ω => f ω (update u i (some (v x)))) (fun _ _ => hi _),
    ← integral_const_mul]
  exact integral_congr_ae (h.mono fun _ ha => ha u i hu)

/-- Constant one, with no factor depending on the labels or the partition. -/
theorem mass_intJ [Fintype α] (hi : IntJ μ f) :
    Jet.mass (intJ μ f) ≤ ∫ ω, Jet.mass (f ω) ∂μ := by
  unfold Jet.mass intJ
  rw [integral_finset_sum _ (f := fun u ω => ‖f ω u‖) (fun u _ => (hi u).norm)]
  exact Finset.sum_le_sum fun _ _ => norm_integral_le_integral_norm _

end integration

#print axioms Cov.zero
#print axioms ZeroSum.base
#print axioms ZeroSum.one
#print axioms Cov.add
#print axioms Cov.neg
#print axioms Cov.sub
#print axioms Cov.sum
#print axioms Cov.scale
#print axioms Cov.prod
#print axioms ZeroSum.prod
#print axioms ZeroSum.pow
#print axioms Cov.tsum
#print axioms Cov.integral
#print axioms mass_intJ
end FH.C86Z
