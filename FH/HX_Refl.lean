/-
FH.HX_Refl: singular values and the trace inequality (I13) of Lemma I.6, and the reflection step (I15) in matrix form.
-/
import FH.HR_I3

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section Svd
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- singular value decomposition -/
theorem svd (C : Matrix n n ℂ) : ∃ (U V : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 ≤ d i) ∧
    C = U * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
  have hH : Herm (Cᴴ * C) := herm_self C
  set v := eV (Cᴴ * C) hH with hv
  have ip : ∀ i j, (inner ℂ (act C (v i)) (act C (v j)) : ℂ) = if i = j then (eE (Cᴴ * C) hH j : ℂ) else 0 := by
    intro i j
    rw [inner_act_left, ← act_mul, eV_eig, inner_smul_right, eV_inner]; split_ifs <;> simp
  set d : n → ℝ := fun i => ‖act C (v i)‖ with hd
  let u : n → Vec n := fun i => ((d i : ℂ)⁻¹) • act C (v i)
  have ho : Orthonormal ℂ (({i | d i ≠ 0} : Set n).restrict u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.restrict_apply, u, inner_smul_left, inner_smul_right, Subtype.mk.injEq]
    by_cases h : i = j
    · subst h
      have hi' : (d i : ℂ) ≠ 0 := by exact_mod_cast hi
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_inv, Complex.conj_ofReal]
      show ((d i)⁻¹ : ℝ) * (((d i)⁻¹ : ℝ) * ((d i : ℂ))^2) = 1
      push_cast; field_simp
    · rw [ip, if_neg h, if_neg h]; simp
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have key : ∀ i, act C (v i) = (d i : ℂ) • b i := by
    intro i
    by_cases h : d i = 0
    · rw [h]; simp only [Complex.ofReal_zero, zero_smul]; exact norm_eq_zero.mp h
    · rw [hb i h]; simp only [u]; rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]
  set W : Matrix n n ℂ := fun i j => b j i with hW
  refine ⟨W, eU (Cᴴ * C) hH, d, ?_, eU_mul' _ _, fun i => norm_nonneg _, ?_⟩
  · ext i j
    have := orthonormal_iff_ite.mp b.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    simp only [mul_apply, conjTranspose_apply, one_apply]
    rw [← this]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · have h3 : C * eU (Cᴴ * C) hH = W * diagonal (fun i => (d i : ℂ)) := by
      ext i j
      have := congrArg (fun w : Vec n => w i) (key j)
      rw [mul_diagonal, mul_apply]
      simp only [act_apply, PiLp.smul_apply, smul_eq_mul] at this
      rw [mul_comm]; exact this
    rw [← h3, mul_assoc, eU_mul, mul_one]

/-- `Tr C†ACB` -/
def tq (C A B : Matrix n n ℂ) : ℝ := (Cᴴ * A * C * B).trace.re
lemma tr4 (d : n → ℝ) (A B : Matrix n n ℂ) :
    (diagonal (fun i => (d i : ℂ)) * A * diagonal (fun i => (d i : ℂ)) * B).trace = ∑ i, ∑ j, ((d i * d j : ℝ) : ℂ) * (A i j * B j i) := by
  unfold trace; refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul]; push_cast; ring
/-- the data of (I13): one pair of positive matrices for all `A, B` -/
theorem polar (C : Matrix n n ℂ) : ∃ P R : Matrix n n ℂ, Pᴴ = P ∧ Rᴴ = R ∧ P * P = C * Cᴴ ∧ R * R = Cᴴ * C ∧
    (∀ A B : Matrix n n ℂ, Herm A → Herm B → tq C A B ≤ (tq P A A + tq R B B) / 2) ∧
    ∀ M : Matrix n n ℂ, (C * Cᴴ) * M = M * (C * Cᴴ) → P * M = M * P := by
  obtain ⟨U, V, d, hU, hV, hd, rfl⟩ := svd C
  have hU' := mul_eq_one_comm.mp hU
  have hV' := mul_eq_one_comm.mp hV
  set Δ : Matrix n n ℂ := diagonal (fun i => (d i : ℂ)) with hΔ
  have hs : Δᴴ = Δ := herm_diag d
  have cy : ∀ (W A : Matrix n n ℂ), ((W * Δ * Wᴴ)ᴴ * A * (W * Δ * Wᴴ) * A).trace = (Δ * (Wᴴ * A * W) * Δ * (Wᴴ * A * W)).trace := by
    intro W A
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hs]
    calc _ = (W * (Δ * Wᴴ * A * W * Δ * Wᴴ * A)).trace := by simp only [mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [mul_assoc]
  refine ⟨U * Δ * Uᴴ, V * Δ * Vᴴ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, hs, mul_assoc]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, hs, mul_assoc]
  · calc _ = U * Δ * (Uᴴ * U) * Δ * Uᴴ := by simp only [mul_assoc]
      _ = U * Δ * (Vᴴ * V) * Δ * Uᴴ := by rw [hU, hV]
      _ = _ := by simp only [conjTranspose_mul, conjTranspose_conjTranspose, hs, mul_assoc]
  · calc _ = V * Δ * (Vᴴ * V) * Δ * Vᴴ := by simp only [mul_assoc]
      _ = V * Δ * (Uᴴ * U) * Δ * Vᴴ := by rw [hU, hV]
      _ = _ := by simp only [conjTranspose_mul, conjTranspose_conjTranspose, hs, mul_assoc]
  · intro A B hA hB
    set A' := Uᴴ * A * U with hA'
    set B' := Vᴴ * B * V with hB'
    have e1 : ((U * Δ * Vᴴ)ᴴ * A * (U * Δ * Vᴴ) * B).trace = (Δ * A' * Δ * B').trace := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hs]
      calc _ = (V * (Δ * Uᴴ * A * U * Δ * Vᴴ * B)).trace := by simp only [mul_assoc]
        _ = _ := by rw [trace_mul_comm, hA', hB']; simp only [mul_assoc]
    have sA : ∀ i j, A' j i = conj (A' i j) := fun i j => by
      have h : A'ᴴ = A' := by rw [hA']; simp only [conjTranspose_mul, conjTranspose_conjTranspose, show Aᴴ = A from hA, mul_assoc]
      conv_lhs => rw [← h]
      rfl
    have sB : ∀ i j, B' j i = conj (B' i j) := fun i j => by
      have h : B'ᴴ = B' := by rw [hB']; simp only [conjTranspose_mul, conjTranspose_conjTranspose, show Bᴴ = B from hB, mul_assoc]
      conv_lhs => rw [← h]
      rfl
    unfold tq; rw [e1, cy U A, cy V B, ← hA', ← hB', tr4, tr4, tr4]
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun j _ => ?_
    rw [sA i j, sB i j, ← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hd i) (hd j))
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((A' i j).re - (B' i j).re), sq_nonneg ((A' i j).im - (B' i j).im)]
  · intro M hM
    have h1 : (U * Δ * Vᴴ) * (U * Δ * Vᴴ)ᴴ = U * (Δ * Δ) * Uᴴ := by
      calc _ = U * Δ * (Vᴴ * V) * Δ * Uᴴ := by simp only [conjTranspose_mul, conjTranspose_conjTranspose, hs, mul_assoc]
        _ = _ := by rw [hV, mul_one]; simp only [mul_assoc]
    rw [h1] at hM
    set M' := Uᴴ * M * U with hM'
    have h2 : (Δ * Δ) * M' = M' * (Δ * Δ) := by
      calc _ = (Uᴴ * U) * (Δ * Δ) * Uᴴ * M * U := by rw [hU, hM']; simp only [mul_assoc, one_mul]
        _ = Uᴴ * (U * (Δ * Δ) * Uᴴ * M) * U := by simp only [mul_assoc]
        _ = Uᴴ * M * U * (Δ * Δ) * (Uᴴ * U) := by rw [hM]; simp only [mul_assoc]
        _ = _ := by rw [hU, mul_one]
    have h3 : Δ * M' = M' * Δ := by
      ext i j
      have := congrFun (congrFun h2 i) j
      rw [hΔ, diagonal_mul_diagonal, diagonal_mul, mul_diagonal] at this
      rw [hΔ, diagonal_mul, mul_diagonal]
      by_cases hz : M' i j = 0
      · simp [hz]
      have h4 : (d i * d i : ℂ) = d j * d j := by
        rw [mul_comm (M' i j)] at this; exact mul_right_cancel₀ hz this
      have h5 : d i * d i = d j * d j := by exact_mod_cast h4
      rw [(mul_self_inj (hd i) (hd j)).mp h5, mul_comm]
    calc _ = U * (Δ * M') * Uᴴ := by
          rw [hM']; calc _ = U * Δ * Uᴴ * M * (U * Uᴴ) := by rw [hU', mul_one]
            _ = _ := by simp only [mul_assoc]
      _ = (U * Uᴴ) * M * U * Δ * Uᴴ := by rw [h3, hM']; simp only [mul_assoc]
      _ = _ := by rw [hU', one_mul]; simp only [mul_assoc]

/-- energy of the matrix `C` with one-sided parts `X, Y` and couplings `A_i ⊗ B_i` -/
def En {ι : Type*} [Fintype ι] (X Y : Matrix n n ℂ) (w : ι → ℝ) (A B : ι → Matrix n n ℂ) (C : Matrix n n ℂ) : ℝ :=
  tq C X 1 + tq C 1 Y - ∑ i, w i * tq C (A i) (B i)
/-- (I15) -/
theorem refl_step (C : Matrix n n ℂ) : ∃ P R : Matrix n n ℂ, tq P 1 1 = tq C 1 1 ∧ tq R 1 1 = tq C 1 1 ∧
    (∀ {ι : Type} [Fintype ι] (X Y : Matrix n n ℂ) (w : ι → ℝ) (A B : ι → Matrix n n ℂ), (∀ i, 0 ≤ w i) → (∀ i, Herm (A i)) → (∀ i, Herm (B i)) →
      (En X X w A A P + En Y Y w B B R) / 2 ≤ En X Y w A B C) ∧
    ∀ M : Matrix n n ℂ, (C * Cᴴ) * M = M * (C * Cᴴ) → P * M = M * P := by
  obtain ⟨P, R, p1, p2, p3, p4, p5, p6⟩ := polar C
  have a1 : ∀ X, tq P X 1 = tq C X 1 := fun X => by
    unfold tq; rw [mul_one, mul_one, p1, trace_mul_comm, ← mul_assoc, p3, trace_mul_comm (Cᴴ * X), ← mul_assoc]
  have a2 : ∀ X, tq P 1 X = tq C X 1 := fun X => by
    unfold tq; rw [mul_one, mul_one, p1, p3, trace_mul_comm (Cᴴ * X), ← mul_assoc]
  have a3 : ∀ X, tq R 1 X = tq C 1 X := fun X => by unfold tq; rw [mul_one, mul_one, p2, p4]
  have a4 : ∀ X, tq R X 1 = tq C 1 X := fun X => by unfold tq; rw [mul_one, mul_one, p2, trace_mul_comm, ← mul_assoc, p4]
  refine ⟨P, R, a1 1, a3 1, ?_, p6⟩
  intro ι _ X Y w A B hw hA hB
  unfold En; rw [a1, a2, a3, a4]
  have : ∑ i, w i * tq C (A i) (B i) ≤ (∑ i, w i * tq P (A i) (A i) + ∑ i, w i * tq R (B i) (B i)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => by have := mul_le_mul_of_nonneg_left (p5 _ _ (hA i) (hB i)) (hw i); linarith
  linarith
end Svd
#print axioms refl_step
end FH.HX
