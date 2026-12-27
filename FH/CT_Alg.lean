import FH.PA_Let
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

/-- Operator covariances on a rectangular slice, including adjoints. -/
structure IT (R : Matrix S T ℂ) (A : Matrix S S ℂ) (B : Matrix T T ℂ) : Prop where
  eq : A * R = R * B
  eq' : Aᴴ * R = R * Bᴴ

namespace IT
variable {R : Matrix S T ℂ} {A C : Matrix S S ℂ} {B E : Matrix T T ℂ}

theorem star (h : IT R A B) : IT R Aᴴ Bᴴ := ⟨h.eq', by simp [h.eq]⟩
theorem zero : IT R 0 0 := ⟨by simp, by simp⟩
theorem one : IT R 1 1 := ⟨by simp, by simp⟩
theorem add (h : IT R A B) (g : IT R C E) : IT R (A+C) (B+E) :=
  ⟨by rw [Matrix.add_mul, Matrix.mul_add, h.eq, g.eq],
   by rw [conjTranspose_add, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, h.eq', g.eq']⟩
theorem sub (h : IT R A B) (g : IT R C E) : IT R (A-C) (B-E) :=
  ⟨by rw [Matrix.sub_mul, Matrix.mul_sub, h.eq, g.eq],
   by rw [conjTranspose_sub, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, h.eq', g.eq']⟩
theorem neg (h : IT R A B) : IT R (-A) (-B) := by simpa using zero.sub h
theorem smul (h : IT R A B) (z : ℂ) : IT R (z • A) (z • B) :=
  ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, h.eq],
   by rw [conjTranspose_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h.eq']⟩
theorem mul (h : IT R A B) (g : IT R C E) : IT R (A*C) (B*E) :=
  ⟨by rw [Matrix.mul_assoc,g.eq,← Matrix.mul_assoc,h.eq,Matrix.mul_assoc],
   by rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,h.eq',← Matrix.mul_assoc,g.eq',Matrix.mul_assoc]⟩
theorem sum {ι : Type} {I : Finset ι} {A : ι → Matrix S S ℂ} {B : ι → Matrix T T ℂ}
    (h : ∀ i ∈ I, IT R (A i) (B i)) : IT R (∑ i ∈ I, A i) (∑ i ∈ I, B i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (R := R))
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a _)).add <| ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem kron (h : IT R A B) (g : IT R C E) : IT (R ⊗ₖ R) (A ⊗ₖ C) (B ⊗ₖ E) :=
  ⟨by rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.eq, g.eq],
   by rw [conjTranspose_kronecker,conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq', g.eq']⟩
theorem left (h : IT R A B) : IT (R ⊗ₖ R) (l1 A) (l1 B) := h.kron one
theorem right (h : IT R A B) : IT (R ⊗ₖ R) (l2 A) (l2 B) := one.kron h
theorem two (h : IT R A B) : IT (R ⊗ₖ R) (HI.two A) (HI.two B) := h.left.add h.right
end IT

#print axioms IT.two
end FH.CT
