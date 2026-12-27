/-
Compare a selected complex jet coordinate with one real density or
current coordinate. At a current label the complex coefficient equals
i times the real signed primitive.
-/
import FH.C86F_Singleton
import FH.C86P_Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open FH.W13 FH.C86P FH.C86Z MeasureTheory Filter
noncomputable section
namespace FH.C86F

variable {α V E : Type} {ι Ω : Type*} [MeasurableSpace Ω]

structure Pick (α V E : Type) where
  i : Fin 4
  a : α
  channel : V ⊕ E
  t : ℝ

def Pick.value (k : Pick α V E) (K : Kernels V E) : ℂ :=
  match k.channel with
  | .inl x => (K.1 x k.t : ℂ)
  | .inr e => Complex.I * (K.2 e k.t : ℂ)

lemma Pick.value_zero (k : Pick α V E) : k.value 0 = 0 := by
  cases h : k.channel <;> simp [value, h]

lemma Pick.value_add (k : Pick α V E) (K U : Kernels V E) :
    k.value (K + U) = k.value K + k.value U := by
  cases h : k.channel <;> simp [value, h, mul_add]

lemma Pick.value_neg (k : Pick α V E) (K : Kernels V E) :
    k.value (-K) = -k.value K := by
  cases h : k.channel <;> simp [value, h]

lemma Pick.value_smul (k : Pick α V E) (r : ℝ) (K : Kernels V E) :
    k.value (r • K) = (r : ℂ) * k.value K := by
  cases h : k.channel <;> simp [value, h, mul_left_comm]

lemma Pick.value_mean (k : Pick α V E) (μ : Measure Ω) (f : Ω → First V E) :
    k.value (First.mean μ f).dir = ∫ ω, k.value (f ω).dir ∂μ := by
  cases h : k.channel <;>
    simp only [value, h, First.mean, First.dir, integral_const_mul, integral_complex_ofReal]

lemma Pick.value_total (k : Pick α V E) (f : ι → First V E) :
    k.value (First.total f).dir = ∑' i, k.value (f i).dir := by
  cases h : k.channel <;>
    simp only [value, h, First.total, First.dir, Complex.ofReal_tsum, tsum_mul_left]

variable [Fintype α]

structure Fits (k : Pick α V E) (J : Jet α) (A : First V E) : Prop where
  base : Jet.zeroProbe J = (A.base : ℂ)
  leg : singletonCF k.i k.a J = k.value A.dir

variable {k : Pick α V E} {J K : Jet α} {A B : First V E}

theorem Fits.fixed (k : Pick α V E) (r : ℝ) :
    Fits k (Jet.base (r : ℂ)) (First.fixed r) :=
  ⟨Jet.zeroProbe_base _, (singletonCF_base _ _ _).trans k.value_zero.symm⟩

theorem Fits.zero (k : Pick α V E) : Fits k 0 0 :=
  ⟨by simp, k.value_zero.symm⟩

theorem Fits.one (k : Pick α V E) : Fits k 1 1 :=
  ⟨by simp, (singletonCF_one _ _).trans k.value_zero.symm⟩

theorem Fits.add (h : Fits k J A) (g : Fits k K B) : Fits k (J+K) (A+B) := by
  constructor
  · rw [map_add, h.base, g.base, First.base_add, Complex.ofReal_add]
  · rw [First.dir_add, k.value_add, ← h.leg, ← g.leg]; rfl

theorem Fits.neg (h : Fits k J A) : Fits k (-J) (-A) := by
  constructor
  · rw [map_neg, h.base, First.base_neg, Complex.ofReal_neg]
  · rw [First.dir_neg, k.value_neg, ← h.leg]; rfl

theorem Fits.sub (h : Fits k J A) (g : Fits k K B) : Fits k (J-K) (A-B) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

theorem Fits.mul (h : Fits k J A) (g : Fits k K B) : Fits k (J*K) (A*B) := by
  constructor
  · rw [map_mul, h.base, g.base, First.base_mul, Complex.ofReal_mul]
  · rw [singletonCF_mul, h.base, g.base, h.leg, g.leg, First.dir_mul,
      k.value_add, k.value_smul, k.value_smul, mul_comm (k.value A.dir)]

theorem Fits.exp (h : Fits k J A) : Fits k (expJ J) A.exp := by
  constructor
  · rw [zero_expJ, h.base, First.base_exp, Complex.ofReal_exp]
  · rw [singletonCF_exp, h.base, h.leg, First.dir_exp, k.value_smul, Complex.ofReal_exp]

theorem Fits.inv (h : Fits k J A) : Fits k (invJ J) A.recip := by
  constructor
  · rw [zero_invJ, h.base, First.base_recip, Complex.ofReal_inv]
  · rw [singletonCF_inv, h.base, h.leg, First.dir_recip, k.value_neg, k.value_smul,
      Complex.ofReal_mul, Complex.ofReal_inv]

theorem Fits.guarded (ad : Prop) (h : ad → Fits k J A) (g : ad → Fits k K B) :
    Fits k (ratioJ ad J K) (First.guarded ad A B) := by
  by_cases b : ad
  · rw [First.guarded_accept b, First.ratio, ratioJ, if_pos b]
    exact (h b).mul (g b).inv
  · rw [First.guarded_reject b, ratioJ_reject b]
    exact Fits.zero k

theorem Fits.sum {S : Finset ι} {f : ι → Jet α} {g : ι → First V E}
    (h : ∀ i ∈ S, Fits k (f i) (g i)) :
    Fits k (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Fits.zero k
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Fits.prod {S : Finset ι} {f : ι → Jet α} {g : ι → First V E}
    (h : ∀ i ∈ S, Fits k (f i) (g i)) :
    Fits k (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Fits.one k
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Fits.total {f : ι → Jet α} {g : ι → First V E} (h : ∀ i, Fits k (f i) (g i)) :
    Fits k (sumJ f) (First.total g) := by
  constructor
  · rw [First.base_total, Complex.ofReal_tsum]
    exact tsum_congr (fun i => (h i).base)
  · rw [k.value_total]
    exact tsum_congr (fun i => (h i).leg)

theorem Fits.mean {μ : Measure Ω} {f : Ω → Jet α} {g : Ω → First V E}
    (h : ∀ᵐ w ∂μ, Fits k (f w) (g w)) : Fits k (intJ μ f) (First.mean μ g) := by
  constructor
  · rw [First.base_mean, ← integral_complex_ofReal]
    exact integral_congr_ae (h.mono fun _ hw => hw.base)
  · rw [k.value_mean]
    exact integral_congr_ae (h.mono fun _ hw => hw.leg)

end FH.C86F

#print axioms FH.C86F.Pick.value_zero
#print axioms FH.C86F.Pick.value_add
#print axioms FH.C86F.Pick.value_neg
#print axioms FH.C86F.Pick.value_smul
#print axioms FH.C86F.Pick.value_mean
#print axioms FH.C86F.Pick.value_total
#print axioms FH.C86F.Fits.fixed
#print axioms FH.C86F.Fits.zero
#print axioms FH.C86F.Fits.one
#print axioms FH.C86F.Fits.add
#print axioms FH.C86F.Fits.neg
#print axioms FH.C86F.Fits.sub
#print axioms FH.C86F.Fits.mul
#print axioms FH.C86F.Fits.exp
#print axioms FH.C86F.Fits.inv
#print axioms FH.C86F.Fits.guarded
#print axioms FH.C86F.Fits.sum
#print axioms FH.C86F.Fits.prod
#print axioms FH.C86F.Fits.total
#print axioms FH.C86F.Fits.mean
