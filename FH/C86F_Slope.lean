/-
First derivatives of the C86Z path jets. The linear event factors are
read separately. No logarithm or inverse of a path weight is used.
-/
import FH.C86F_Fits
import FH.C86Z_Events

open FH.W13 FH.W13.Slot FH.C86Z FH.C86P
noncomputable section
namespace FH.C86F
variable {α T X E V B : Type} {ι : Type*} [Fintype α] {i : Fin 4} {a : α}

def FactorLeg (i : Fin 4) (a : α) (J : Jet α) (w : ℂ) : Prop :=
  singletonCF i a J = Jet.zeroProbe J * w

lemma FactorLeg.base (i : Fin 4) (a : α) (z : ℂ) :
    FactorLeg i a (Jet.base z) 0 := by
  rw [FactorLeg, singletonCF_base, mul_zero]

lemma FactorLeg.mul {A D : Jet α} {u w : ℂ} (h : FactorLeg i a A u) (g : FactorLeg i a D w) :
    FactorLeg i a (A * D) (u + w) := by
  unfold FactorLeg at *
  rw [singletonCF_mul, h, g, map_mul]
  ring

lemma FactorLeg.prod {S : Finset ι} {A : ι → Jet α} {w : ι → ℂ}
    (h : ∀ j ∈ S, FactorLeg i a (A j) (w j)) :
    FactorLeg i a (∏ j ∈ S, A j) (∑ j ∈ S, w j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact FactorLeg.base i a 1
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j S)).mul
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))

lemma singletonCF_linear (i : Fin 4) (a : α) (f : α → ℂ) :
    singletonCF i a (linear f) = f a := by
  simpa only [if_true] using linear_leg f vacant i rfl a

lemma FactorLeg.weight (i : Fin 4) (a : α) (f p : α → ℂ) :
    FactorLeg i a (C86Z.weight f p) (f a) := by
  rw [FactorLeg, C86Z.weight, singletonCF_mul, singletonCF_base, zero_mul, add_zero,
    singletonCF_exp, singletonCF_linear, map_mul, zero_expJ, mul_assoc]

theorem FactorLeg.fits {k : Pick α V B} {J : Jet α} {K : Kernels V B} {r : ℝ}
    (h : FactorLeg k.i k.a J (k.value K)) (hz : Jet.zeroProbe J = (r : ℂ)) :
    Fits k J (First.weight r K) := by
  refine ⟨hz, ?_⟩
  rw [First.dir_weight, k.value_smul, ← hz]
  exact h

variable [Fintype T] [Fintype X] [Fintype E]

lemma FactorLeg.event (i : Fin 4) (a : Coord T X E) (z : ℂ) (g : E → ℂ)
    (w : ℂ) (h : eventOnly g a = z * w) : FactorLeg i a (eventJ z g 0) w := by
  rw [FactorLeg, zero_event, eventJ]
  change singletonCF i a (Jet.base _) + singletonCF i a (linear _) = _
  rw [singletonCF_base, zero_add, singletonCF_linear, h]

variable [Fintype ι]

theorem FactorLeg.path (i : Fin 4) (a : Coord T X E) (z : ℂ) (f : T → X → ℂ)
    (b : ι → ℂ) (g : ι → E → ℂ) (w : ι → ℂ) (h : ∀ j, eventOnly (g j) a = b j * w j) :
    FactorLeg i a (pathJ z f b g 0) (exposure f a + ∑ j, w j) := by
  have h₁ := (FactorLeg.weight i a (exposure f) 0).mul
    (FactorLeg.prod (S := Finset.univ) (fun j _ => FactorLeg.event i a (b j) (g j) (w j) (h j)))
  have h₂ := (FactorLeg.base i a z).mul h₁
  rw [zero_add] at h₂
  exact h₂

theorem FactorLeg.density (i : Fin 4) (t : T) (x : X) (z : ℂ) (f : T → X → ℂ)
    (b : ι → ℂ) (g : ι → E → ℂ) :
    FactorLeg i (C86Z.density t x) (pathJ z f b g 0) (f t x) := by
  have h := FactorLeg.path i (C86Z.density t x) z f b g (fun _ => 0)
    (fun j => by simp [eventOnly, C86Z.density])
  rw [Finset.sum_const_zero, add_zero] at h
  exact h

theorem FactorLeg.current (i : Fin 4) (e : E) (z : ℂ) (f : T → X → ℂ)
    (b : ι → ℂ) (g : ι → E → ℂ) (w : ι → ℝ)
    (h : ∀ j, g j e = b j * (Complex.I * (w j : ℂ))) :
    FactorLeg i (Sum.inr e) (pathJ z f b g 0) (Complex.I * ((∑ j, w j : ℝ) : ℂ)) := by
  have hh := FactorLeg.path i (Sum.inr e) z f b g (fun j => Complex.I * (w j : ℂ)) h
  rw [show exposure f (Sum.inr e : Coord T X E) = 0 from rfl, zero_add,
    ← Finset.mul_sum, ← Complex.ofReal_sum] at hh
  exact hh

end FH.C86F

#print axioms FH.C86F.FactorLeg.base
#print axioms FH.C86F.FactorLeg.mul
#print axioms FH.C86F.FactorLeg.prod
#print axioms FH.C86F.singletonCF_linear
#print axioms FH.C86F.FactorLeg.weight
#print axioms FH.C86F.FactorLeg.fits
#print axioms FH.C86F.FactorLeg.event
#print axioms FH.C86F.FactorLeg.path
#print axioms FH.C86F.FactorLeg.density
#print axioms FH.C86F.FactorLeg.current
