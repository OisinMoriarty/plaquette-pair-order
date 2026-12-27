/-
FH.HX_TJ: the filters of Step 1 satisfy the hypotheses of `letter_E` with constants uniform in `L`; `Wd` for a pair of filters.
-/
import FH.HX_TH
import FH.HX_TI
import FH.HX_H2

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

/-- the pair `φ, φ'` -/
structure Pr (φ φ' : ℝ → ℝ) (w : ℝ) : Prop where
  w0 : 0 < w
  sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  b : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1
  b' : ∀ t, 0 ≤ φ' t ∧ φ' t ≤ 1
  one : ∀ t, φ t ≠ 0 → φ' t = 1
  sep : ∀ s t, φ s ≠ 0 → φ' t ≠ 1 → w ≤ |s - t|

theorem cutC {φ φ' : ℝ → ℝ} {w : ℝ} (h : Pr φ φ' w) : ∃ c : ℝ, 1 ≤ c ∧ ∀ L : ℕ, ∀ _ : NeZero L, ∀ μ : ℝ, |μ| ≤ 1 →
    Cut c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (Hm L μ) (gP L φ) (gP L φ') ∧
    ∀ q, Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (Hm L μ) (gP L φ) (gP L φ') (bp (bS L) q) ∧ Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (Hm L μ) (gP L φ) (gP L φ') (bp (bS L) q)ᴴ := by
  obtain ⟨C0, h0, f0⟩ := fnQ h.sm 0
  obtain ⟨C2, h2, f2⟩ := fnQ h.sm 2
  have bb : ∀ t, |φ t| ≤ 1 := fun t => by rw [abs_of_nonneg (h.b t).1]; exact (h.b t).2
  have bb' : ∀ t, |1 - φ' t| ≤ 1 := fun t => by have := h.b' t; rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨S1, s1, q1⟩ := sepQ (φ := fun t => 1 - φ' t) (φ' := φ) h.w0 (fun s hs t ht => by rw [abs_sub_comm]; exact h.sep t s ht (fun e => hs (by show 1 - φ' s = 0; rw [e, sub_self]))) (fun t _ _ => bb' t) (fun t _ _ => bb t) 6
  obtain ⟨S2, s2, q2⟩ := sepQ (φ := φ) (φ' := fun t => 1 - φ' t) h.w0 (fun s hs t ht => h.sep s t hs (fun e => ht (by show 1 - φ' t = 0; rw [e, sub_self]))) (fun t _ _ => bb t) (fun t _ _ => bb' t) 6
  refine ⟨1 + 192 * C2 + C0 * (192 * C2) + 48 + S1 * 12288 + S2 * 12288, by have := mul_nonneg h0 h2; linarith, fun L nz μ hμ => ?_⟩
  have hN := Nn_pos (L := L)
  set κ := (Nn L)⁻¹ with hκ
  have k0 : 0 ≤ κ := kNn
  have kN : Nn L * κ = 1 := mul_inv_cancel₀ hN.ne'
  have N1 : 1 ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    unfold Nn; exact one_le_pow₀ this
  have k1 : κ ≤ 1 := inv_le_one_of_one_le₀ N1
  have I := instP (L := L)
  have F0 := (f0 _ _ _ _ I).2
  have F2 := (f2 _ _ _ _ I).2
  set c := 1 + 192 * C2 + C0 * (192 * C2) + 48 + S1 * 12288 + S2 * 12288 with hc
  have hh := mul_nonneg h0 h2
  have B1 := I.le _ I.b
  set g := gP L φ with hg
  have e1 : 1 - gP L φ' = fnP (bp (bS L) 0) fun t => 1 - φ' t := by rw [gP_fn, ← fnP_one (bp (bS L) 0), fnP_sub]
  have H3 := Hm_Q (L := L) 3 hμ
  have H2 := Hm_Q (L := L) 2 hμ
  have H6 := Hm_Q (L := L) 6 hμ
  have swap : ∀ {k : ℕ} {a : ℝ} {A B : SOp L}, Q (NP L) κ k a (brk A B) → Q (NP L) κ k a (brk B A) := fun {k a A B} hq => by
    rw [brk_swap]; have := hq.smul (-1); rwa [norm_neg, norm_one, one_mul] at this
  have QC : Q (NP L) κ 2 (192 * C2) (brk (Hm L μ) g) := swap ((F2 _ _ H3).mono k0 (le_of_eq (by
    rw [show (3:ℝ) * 4^3 * Nn L = 192 * Nn L by ring]; calc C2 * (192 * Nn L * κ) = 192 * C2 * (Nn L * κ) := by ring
      _ = _ := by rw [kN, mul_one])))
  have c1 : 1 ≤ c := by rw [hc]; linarith
  have c2 : 192 * C2 ≤ c := by rw [hc]; linarith
  have e0 : 0 ≤ c * κ^5 := by positivity
  have K6 : 3 * 4^6 * Nn L * κ^6 = 12288 * κ^5 := by calc _ = 12288 * κ^5 * (Nn L * κ) := by ring
                                                   _ = _ := by rw [kN, mul_one]
  have cut : Cut c κ (c * κ^5) (Hm L μ) g (gP L φ') := by
    refine ⟨c1, k0, e0, fnP_h _ _, fnP_h _ _, ?_, ?_, ?_, ?_, QC.op.trans c2, ?_, ?_, ?_⟩
    · rw [hg, gP_fn, gP_fn, fnP_mul]; congr 1; funext t; by_cases z : φ t = 0
      · rw [z, zero_mul]
      · rw [h.one t z, mul_one]
    · rw [hg, gP_fn, gP_fn, fnP_mul]; congr 1; funext t; by_cases z : φ t = 0
      · rw [z, mul_zero]
      · rw [h.one t z, one_mul]
    · exact fnP_le B1 zero_le_one fun t _ _ => bb t
    · exact fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (h.b' t).1]; exact (h.b' t).2
    · refine ((F0 _ _ (QC.le (by norm_num))).op).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hc]; linarith) k0
    · rw [e1]; refine (q1 _ _ _ _ I _ _ H6).trans ?_
      rw [K6, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
    · rw [e1]; refine (q2 _ _ _ _ I _ _ H6).trans ?_
      rw [K6, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have lt : ∀ A : SOp L, A ∈ NP L → Aᴴ ∈ NP L → Let c κ (c * κ^5) (Hm L μ) g (gP L φ') A := fun A hA hA' => by
    have g2 := F2 _ _ (I.m 3 hA)
    have b4 : Q (NP L) κ 1 (48 * Nn L * κ) (brk (Hm L μ) A) := swap ((H2.mono k0 (le_of_eq (by ring))).2 A hA)
    have q8 : C2 * (2^3 * κ) ≤ c * κ := by
      calc _ = 8 * C2 * κ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) k0
    refine ⟨I.le _ hA, g2.op.trans q8, ?_, ?_, ?_, ?_⟩
    · refine (g2.2 _ hA').op.trans ?_
      calc C2 * (2^3 * κ) * κ ≤ c * κ * κ := mul_le_mul_of_nonneg_right q8 k0
        _ = _ := by ring
    · exact ((QC.2 _ hA).op).trans (mul_le_mul_of_nonneg_right c2 k0)
    · refine ((b4.2 _ hA').op).trans ?_
      calc 48 * Nn L * κ * κ = 48 * (Nn L * κ) * κ := by ring
        _ = 48 * κ := by rw [kN, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) k0
    · rw [e1]; refine (q2 _ _ _ _ I _ _ (I.m 6 hA)).trans ?_
      have : κ^6 ≤ κ^5 := pow_le_pow_of_le_one k0 k1 (by norm_num)
      calc S2 * (2^6 * κ^6) ≤ S2 * (2^6 * κ^5) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by norm_num)) s2
        _ = S2 * 64 * κ^5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  exact ⟨cut, fun q => ⟨lt _ (bp_NP q) (bps_NP q), lt _ (bps_NP q) (by rw [conjTranspose_conjTranspose]; exact bp_NP q)⟩⟩

section P
variable {L : ℕ} [NeZero L]
/-- Parseval -/
lemma pars1 : ∑ q, (bp (bS L) q)ᴴ * bp (bS L) q = ((Nn L)⁻¹:ℂ) • ∑ x, (bS L x)ᴴ * bS L x := by
  have : ∀ q : Site L, (bp (bS L) q)ᴴ * bp (bS L) q = ∑ x, ∑ y, (((Nn L)⁻¹:ℂ) * ((Nn L)⁻¹:ℂ) * chi q (x - y)) • ((bS L x)ᴴ * bS L y) := fun q => by
    unfold bp; rw [conjTranspose_smul, smul_mul_smul_comm, conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul]; congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, chi_conj, sub_eq_add_neg, chi_add]
  simp only [this]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single x]
  · rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, sub_self, if_pos rfl]; congr 1; have := NnC (L := L); field_simp
  · intro y _ hy; rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, if_neg (sub_ne_zero.mpr (Ne.symm hy)), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma pars2 : ∑ q, bp (bS L) q * (bp (bS L) q)ᴴ = ((Nn L)⁻¹:ℂ) • ∑ x, bS L x * (bS L x)ᴴ := by
  have : ∀ q : Site L, bp (bS L) q * (bp (bS L) q)ᴴ = ∑ x, ∑ y, (((Nn L)⁻¹:ℂ) * ((Nn L)⁻¹:ℂ) * chi q (y - x)) • (bS L x * (bS L y)ᴴ) := fun q => by
    unfold bp; rw [conjTranspose_smul, smul_mul_smul_comm, conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul]; congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, chi_conj, sub_eq_add_neg, chi_add, mul_comm (chi q (-x))]
  simp only [this]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single x]
  · rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, sub_self, if_pos rfl]; congr 1; have := NnC (L := L); field_simp
  · intro y _ hy; rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, if_neg (sub_ne_zero.mpr hy), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma avg_le (F : Site L → SOp L) (h : ∀ x, opN (F x) ≤ 1) : opN (((Nn L)⁻¹:ℂ) • ∑ x, F x) ≤ 1 := by
  refine (opN_smul' _ _).trans ?_
  rw [nNi, inv_mul_le_iff₀ Nn_pos, mul_one]
  refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_N, mul_one]
lemma pars_sn {ρ : SOp L} (hs : IsState ρ) (g : SOp L) : ∑ q, (sn ρ (bp (bS L) q * g)^2 + sn ρ ((bp (bS L) q)ᴴ * g)^2) ≤ 2 * sn ρ g ^ 2 := by
  have e : ∀ A : Site L → SOp L, opN (∑ q, (A q)ᴴ * A q) ≤ 1 → ∑ q, sn ρ (A q * g)^2 ≤ sn ρ g ^ 2 := fun A hA => by
    have : ∑ q, sn ρ (A q * g)^2 = (ex ρ (gᴴ * (∑ q, (A q)ᴴ * A q) * g)).re := by
      rw [Finset.mul_sum, Finset.sum_mul, ex_sum', Complex.re_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [sn_sq hs, conjTranspose_mul]; simp only [mul_assoc]
    rw [this]; refine (Complex.re_le_norm _).trans ((sn_cs3 hs _ _ _).trans ?_)
    rw [pow_two]; exact mul_le_of_le_one_left (mul_nonneg (sn_nn _) (sn_nn _)) hA
  rw [Finset.sum_add_distrib]
  have h1 := e (fun q => bp (bS L) q) (by rw [pars1]; exact avg_le _ fun x => nx_le x)
  have h2 := e (fun q => (bp (bS L) q)ᴴ) (by
    simp only [conjTranspose_conjTranspose]; rw [pars2]
    exact avg_le _ fun x => (opN_mul _ _).trans (mul_le_one₀ (bS_le _) (opN_nonneg _) ((opN_star_le _).trans (bS_le _))))
  linarith
end P
end FH.HX.Pm
#print axioms FH.HX.Pm.cutC
#print axioms FH.HX.Pm.pars_sn
