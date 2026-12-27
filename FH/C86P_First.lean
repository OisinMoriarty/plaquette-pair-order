/-
First probes in H.4. A coefficient is real at zero probes and carries the
two real responses B and C = -i ∂z. Multiplication is the ordinary product
rule, and the guarded ratio has an explicit inverse proof on its domain.
-/
import FH.C86P_Path

noncomputable section
namespace FH.C86P

def First (V E : Type*) := ℝ × Kernels V E

namespace First
variable {V E : Type*}

def base (A : First V E) : ℝ := A.1
def dir (A : First V E) : Kernels V E := A.2

@[ext] theorem ext {A B : First V E} (h : A.base = B.base) (k : A.dir = B.dir) :
    A = B := Prod.ext h k

instance : AddCommGroup (First V E) := inferInstanceAs (AddCommGroup (ℝ × Kernels V E))
instance : One (First V E) := ⟨(1, 0)⟩
instance : Mul (First V E) :=
  ⟨fun A B => (A.base * B.base, A.base • B.dir + B.base • A.dir)⟩

@[simp] theorem base_zero : (0 : First V E).base = 0 := rfl
@[simp] theorem dir_zero : (0 : First V E).dir = 0 := rfl
@[simp] theorem base_one : (1 : First V E).base = 1 := rfl
@[simp] theorem dir_one : (1 : First V E).dir = 0 := rfl
@[simp] theorem base_add (A B : First V E) : (A+B).base = A.base + B.base := rfl
@[simp] theorem dir_add (A B : First V E) : (A+B).dir = A.dir + B.dir := rfl
@[simp] theorem base_sub (A B : First V E) : (A-B).base = A.base - B.base := rfl
@[simp] theorem dir_sub (A B : First V E) : (A-B).dir = A.dir - B.dir := rfl
@[simp] theorem base_neg (A : First V E) : (-A).base = -A.base := rfl
@[simp] theorem dir_neg (A : First V E) : (-A).dir = -A.dir := rfl
@[simp] theorem base_mul (A B : First V E) : (A*B).base = A.base * B.base := rfl
@[simp] theorem dir_mul (A B : First V E) :
    (A*B).dir = A.base • B.dir + B.base • A.dir := rfl

instance commRing : CommRing (First V E) where
  mul_comm A B := ext (mul_comm _ _) (add_comm _ _)
  mul_assoc A B C := by
    refine ext (mul_assoc _ _ _) ?_
    simp only [dir_mul, base_mul, smul_add, ← mul_smul]
    rw [mul_comm C.base A.base, mul_comm C.base B.base, add_assoc]
  one_mul A := by apply ext <;> simp
  mul_one A := by apply ext <;> simp
  left_distrib A B C := by
    refine ext (mul_add _ _ _) ?_
    simp only [dir_mul, base_add, dir_add, smul_add, add_smul, add_add_add_comm]
  right_distrib A B C := by
    refine ext (add_mul _ _ _) ?_
    simp only [dir_mul, base_add, dir_add, smul_add, add_smul, add_add_add_comm]
  zero_mul A := by apply ext <;> simp
  mul_zero A := by apply ext <;> simp

def baseHom : First V E →+* ℝ where
  toFun := base
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def dirHom : First V E →+ Kernels V E where
  toFun := dir
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem base_sum {ι : Type*} (I : Finset ι) (A : ι → First V E) :
    (∑ i ∈ I, A i).base = ∑ i ∈ I, (A i).base := map_sum baseHom A I

@[simp] theorem dir_sum {ι : Type*} (I : Finset ι) (A : ι → First V E) :
    (∑ i ∈ I, A i).dir = ∑ i ∈ I, (A i).dir := map_sum dirHom A I

@[simp] theorem base_prod {ι : Type*} (I : Finset ι) (A : ι → First V E) :
    (∏ i ∈ I, A i).base = ∏ i ∈ I, (A i).base := map_prod baseHom A I

def fixed (w : ℝ) : First V E := (w, 0)
def weight (w : ℝ) (K : Kernels V E) : First V E := (w, w • K)
def exp (A : First V E) : First V E := weight (Real.exp A.base) A.dir
def recip (A : First V E) : First V E := (A.base⁻¹, -((A.base⁻¹ * A.base⁻¹) • A.dir))

@[simp] theorem base_fixed (w : ℝ) : (fixed w : First V E).base = w := rfl
@[simp] theorem dir_fixed (w : ℝ) : (fixed w : First V E).dir = 0 := rfl
@[simp] theorem base_weight (w : ℝ) (K : Kernels V E) : (weight w K).base = w := rfl
@[simp] theorem dir_weight (w : ℝ) (K : Kernels V E) : (weight w K).dir = w • K := rfl
@[simp] theorem base_exp (A : First V E) : A.exp.base = Real.exp A.base := rfl
@[simp] theorem dir_exp (A : First V E) : A.exp.dir = Real.exp A.base • A.dir := rfl
@[simp] theorem base_recip (A : First V E) : A.recip.base = A.base⁻¹ := rfl
@[simp] theorem dir_recip (A : First V E) :
    A.recip.dir = -((A.base⁻¹ * A.base⁻¹) • A.dir) := rfl

theorem weight_zero (K : Kernels V E) : weight 0 K = 0 := by apply ext <;> simp

theorem weight_mul (a b : ℝ) (K U : Kernels V E) :
    weight a K * weight b U = weight (a*b) (K+U) := by
  refine ext rfl ?_
  simp only [dir_mul, base_weight, dir_weight, smul_add, ← mul_smul]
  rw [mul_comm b a, add_comm]

theorem recip_mul {A : First V E} (h : A.base ≠ 0) : A.recip * A = 1 := by
  refine ext (inv_mul_cancel₀ h) ?_
  simp only [dir_mul, base_recip, dir_recip, smul_neg, ← mul_smul,
    ← mul_assoc, mul_inv_cancel₀ h, one_mul, add_neg_cancel, dir_one]

def ratio (N D : First V E) : First V E := N * D.recip

@[simp] theorem base_ratio (N D : First V E) : (ratio N D).base = N.base / D.base :=
  (div_eq_mul_inv _ _).symm

theorem ratio_mul (N D : First V E) (h : D.base ≠ 0) : ratio N D * D = N := by
  rw [ratio, mul_assoc, recip_mul h, mul_one]

open Classical in
def guarded (admit : Prop) (N D : First V E) : First V E :=
  if admit then ratio N D else 0

theorem guarded_reject {admit : Prop} (h : ¬admit) (N D : First V E) :
    guarded admit N D = 0 := by simp [guarded, h]

theorem guarded_accept {admit : Prop} (h : admit) (N D : First V E) :
    guarded admit N D = ratio N D := by simp [guarded, h]

#print axioms ext
#print axioms commRing
#print axioms base_zero
#print axioms dir_zero
#print axioms base_one
#print axioms dir_one
#print axioms base_add
#print axioms dir_add
#print axioms base_sub
#print axioms dir_sub
#print axioms base_neg
#print axioms dir_neg
#print axioms base_mul
#print axioms dir_mul
#print axioms baseHom
#print axioms dirHom
#print axioms base_sum
#print axioms dir_sum
#print axioms base_prod
#print axioms base_fixed
#print axioms dir_fixed
#print axioms base_weight
#print axioms dir_weight
#print axioms base_exp
#print axioms dir_exp
#print axioms base_recip
#print axioms dir_recip
#print axioms weight_zero
#print axioms weight_mul
#print axioms recip_mul
#print axioms base_ratio
#print axioms ratio_mul
#print axioms guarded_reject
#print axioms guarded_accept
end First
end FH.C86P
