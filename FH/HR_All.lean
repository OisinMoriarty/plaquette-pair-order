/-
FH.HR_All (second encoding of Parts H, I).
* `Theorem_0_1_from`: Theorem 0.1 (statement of FH.A_Model) from the assumptions that are still named: Lemma A.1, H.1, H.21 (as `HInput`), I.1 (`I_1'`),
  I.6 to I.10, I.13, I.14, I.15.  Proved, hence not in the list: I.2, I.3, I.4, I.5, I.11, I.12, I.16, conservation, translation invariance of `ρ̃`.
* `H_2_prod_proof`: product rule of H.2 on two copies.
-/
import FH.HR_I3
import FH.HR_Main
import FH.I_Seed

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedVariables false
noncomputable section
namespace FH.HR
open FH.HI

/-- what is still assumed about one good plaquette; constants in the order of the text -/
def Left (D : Local) : Prop :=
  ∃ CT c Cβ C1 ε1 : ℝ, 0 ≤ CT ∧ 0 < c ∧ 0 ≤ C1 ∧ 0 < ε1 ∧ I_1' D C1 ε1 ∧
  ∃ Ctr εH : ℝ, 0 ≤ Ctr ∧ 0 < εH ∧ HInput D CT Ctr c Cβ εH ∧
  ∃ C13 ε13 C14 ε14 : ℝ, 0 ≤ C13 ∧ 0 < ε13 ∧ 0 ≤ C14 ∧ 0 < ε14 ∧ I_13 D Ctr C13 ε13 ∧ I_14 D Ctr C14 ε14
theorem I_16_from {D : Local} (hD : D.Good) (h : Left D) (h6 : I_6) (h7 : I_7) (h8 : I_8) (h9 : I_9) (h10 : I_10) (h15 : I_15) : I_16 D := by
  obtain ⟨CT, c, Cβ, C1, ε1, a1, a2, a3, a4, h1, Ctr, εH, b1, b2, hH, C13, ε13, C14, ε14, d1, d2, d3, d4, h13, h14⟩ := h
  obtain ⟨C3, ε3, e1, e2, h3⟩ := I_3_proof hD a3 b1 a4 h1 (I_6a_of h6)
  exact I_16_of' hD a2 a1 b1 ⟨b2, a4, e2, d2, d4⟩ ⟨a3, e1, d1, d3⟩ hH h1 (I_2_proof hD) h3 (I_11_of h7 h8 h9) (I_12_of h7 h8 h10) h13 h14 h15
theorem Theorem_0_1_from (hA1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r) (h : ∀ D : Local, D.Good → Left D)
    (h6 : I_6) (h7 : I_7) (h8 : I_8) (h9 : I_9) (h10 : I_10) (h15 : I_15) : FH.A.Theorem_0_1 :=
  Theorem_0_1_of hA1 fun D hD => I_16_from hD (h D hD) h6 h7 h8 h9 h10 h15

/-! ## H.2, two copies -/
section Two
variable {n : Type} [Fintype n] [DecidableEq n]
lemma fcal_sum {H : Matrix n n ℂ} (hH : Herm H) (f : ℝ → ℂ) : fcal H f = ∑ a ∈ Finset.univ.image (eE H hH), f a • spj H a := by
  calc fcal H f = fcal H f * ∑ a ∈ Finset.univ.image (eE H hH), spj H a := by rw [spj_sum hH, mul_one]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => fcal_eig hH f _ a (spj_mul hH a)
lemma fcal_l1 {H : Matrix n n ℂ} (hH : Herm H) (f : ℝ → ℂ) : fcal (H ⊗ₖ (1 : Matrix n n ℂ)) f = fcal H f ⊗ₖ (1 : Matrix n n ℂ) := by
  have h2 : Herm (H ⊗ₖ (1 : Matrix n n ℂ)) := by unfold Herm; rw [conjTranspose_kronecker, conjTranspose_one, show Hᴴ = H from hH]
  have e : ∀ g : ℝ → ℂ, (∑ a ∈ Finset.univ.image (eE H hH), g a • spj H a) ⊗ₖ (1 : Matrix n n ℂ) = ∑ a ∈ Finset.univ.image (eE H hH), g a • (spj H a ⊗ₖ (1 : Matrix n n ℂ)) := by
    intro g; ext i j; simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have s1 : ∑ a ∈ Finset.univ.image (eE H hH), spj H a ⊗ₖ (1 : Matrix n n ℂ) = 1 := by
    have := e fun _ => 1; simp only [one_smul] at this; rw [← this, spj_sum hH, one_kronecker_one]
  rw [fcal_sum hH, e]
  calc _ = fcal (H ⊗ₖ (1 : Matrix n n ℂ)) f * ∑ a ∈ Finset.univ.image (eE H hH), spj H a ⊗ₖ (1 : Matrix n n ℂ) := by rw [s1, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => fcal_eig h2 f _ a ?_
      rw [← mul_kronecker_mul, spj_mul hH, one_mul, smul_kronecker]
lemma fcal_l2 {H : Matrix n n ℂ} (hH : Herm H) (f : ℝ → ℂ) : fcal ((1 : Matrix n n ℂ) ⊗ₖ H) f = (1 : Matrix n n ℂ) ⊗ₖ fcal H f := by
  have h2 : Herm ((1 : Matrix n n ℂ) ⊗ₖ H) := by unfold Herm; rw [conjTranspose_kronecker, conjTranspose_one, show Hᴴ = H from hH]
  have e : ∀ g : ℝ → ℂ, (1 : Matrix n n ℂ) ⊗ₖ (∑ a ∈ Finset.univ.image (eE H hH), g a • spj H a) = ∑ a ∈ Finset.univ.image (eE H hH), g a • ((1 : Matrix n n ℂ) ⊗ₖ spj H a) := by
    intro g; ext i j; simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have s1 : ∑ a ∈ Finset.univ.image (eE H hH), (1 : Matrix n n ℂ) ⊗ₖ spj H a = 1 := by
    have := e fun _ => 1; simp only [one_smul] at this; rw [← this, spj_sum hH, one_kronecker_one]
  rw [fcal_sum hH, e]
  calc _ = fcal ((1 : Matrix n n ℂ) ⊗ₖ H) f * ∑ a ∈ Finset.univ.image (eE H hH), (1 : Matrix n n ℂ) ⊗ₖ spj H a := by rw [s1, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => fcal_eig h2 f _ a ?_
      rw [← mul_kronecker_mul, spj_mul hH, one_mul, kronecker_smul]
/-- the Gibbs weight of two layers is the product -/
theorem gexp_two {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : gexp β (two H) = gexp β H ⊗ₖ gexp β H := by
  have h1 : Herm (H ⊗ₖ (1 : Matrix n n ℂ)) := by unfold Herm; rw [conjTranspose_kronecker, conjTranspose_one, show Hᴴ = H from hH]
  have h2 : Herm ((1 : Matrix n n ℂ) ⊗ₖ H) := by unfold Herm; rw [conjTranspose_kronecker, conjTranspose_one, show Hᴴ = H from hH]
  have hc : (H ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ H) = ((1 : Matrix n n ℂ) ⊗ₖ H) * (H ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  have := gexp_add h1 h2 hc β
  rw [show two H = H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H from rfl, this]
  unfold gexp; rw [fcal_l1 hH, fcal_l2 hH, ← mul_kronecker_mul, mul_one, one_mul]
theorem gib_two {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (A B : Matrix n n ℂ) : HI.gib β (two H) (A ⊗ₖ B) = HI.gib β H A * HI.gib β H B := by
  have ht : ((gexp β (two H)).trace) = (gexp β H).trace * (gexp β H).trace := by rw [gexp_two hH, trace_kronecker]
  have hr : ((gexp β H).trace).im = 0 := by
    have h := ex_real (ρ := gexp β H) (A := 1) (by
      unfold Herm gexp fcal
      split_ifs with hx
      · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]; congr 3
        funext i; simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]) herm_one
    unfold ex at h; rwa [mul_one] at h
  have hp : (pf β (two H) : ℝ) = pf β H * pf β H := by unfold pf; rw [ht, Complex.mul_re, hr]; ring
  unfold HI.gib; rw [hp, gexp_two hH, ← mul_kronecker_mul, trace_kronecker]; push_cast
  rw [div_mul_div_comm]
theorem H_2_prod_proof : H_2_prod := by
  intro n _ _ _ H A A' β hH hβ
  have key : (A ⊗ₖ A')ᴴ * (two H * (A ⊗ₖ A') - (A ⊗ₖ A') * two H) = (Aᴴ * (H * A - A * H)) ⊗ₖ (A'ᴴ * A') + (Aᴴ * A) ⊗ₖ (A'ᴴ * (H * A' - A' * H)) := by
    have e1 : two H * (A ⊗ₖ A') = (H * A) ⊗ₖ A' + A ⊗ₖ (H * A') := by
      rw [show two H = H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H from rfl, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]
    have e2 : (A ⊗ₖ A') * two H = (A * H) ⊗ₖ A' + A ⊗ₖ (A' * H) := by
      rw [show two H = H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H from rfl, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
    rw [e1, e2, conjTranspose_kronecker, mul_sub, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_sub, mul_sub]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring
  have real : ∀ B : Matrix n n ℂ, (HI.gib β H (Bᴴ * B)).im = 0 := by
    intro B; rw [gib_star_mul hH, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_im]
  have add : ∀ X Y : Matrix (n × n) (n × n) ℂ, HI.gib β (two H) (X + Y) = HI.gib β (two H) X + HI.gib β (two H) Y := by
    intro X Y; unfold HI.gib; rw [mul_add, trace_add, add_div]
  unfold EG; rw [key, add, gib_two hH, gib_two hH, Complex.add_re, Complex.mul_re, Complex.mul_re, real, real]; unfold dG; ring
end Two
#print axioms I_16_from
#print axioms Theorem_0_1_from
#print axioms H_2_prod_proof
end FH.HR
