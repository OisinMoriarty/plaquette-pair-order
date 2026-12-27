/-
FH.HX_TC: brackets for the pure model: normalised sums of one-site spin operators form an `Inst` (`instP`), the Hamiltonian `H_X - μ∑n_x` has
bracket size `O(N)` (`Hm_Q`), and the cut-off estimate (H7) for any `Inst` (`sepQ`).
-/
import FH.HX_TB
import FH.HX_Lo
import FH.HX_H4

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section P
variable {L : ℕ} [NeZero L]
/-- normalised sums of one-site operators -/
def NP (L : ℕ) [NeZero L] : Set (SOp L) := {U | ∃ (c : Site L → ℂ) (m : Site L → SOp L), (∀ x, ‖c x‖ ≤ 1) ∧ (∀ x, Lo {x} (m x) ∧ opN (m x) ≤ 1) ∧ U = ((Nn L)⁻¹ : ℂ) • ∑ x, c x • m x}
lemma nNi : ‖((Nn L)⁻¹ : ℂ)‖ = (Nn L)⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Nn_pos.le]
lemma chi_n1 (q x : Site L) : ‖chi q x‖ = 1 := by
  have := chi_unit q x; have h := congrArg norm this
  rw [norm_mul, RCLike.norm_conj, norm_one] at h
  nlinarith [norm_nonneg (chi q x)]
lemma bp_NP (q : Site L) : bp (bS L) q ∈ NP L := ⟨fun x => conj (chi q x), bS L, fun x => by rw [RCLike.norm_conj, chi_n1], fun x => ⟨bS_lo (by simp), bS_le x⟩, rfl⟩
lemma bps_NP (q : Site L) : (bp (bS L) q)ᴴ ∈ NP L := ⟨fun x => chi q x, fun x => (bS L x)ᴴ, fun x => (chi_n1 _ _).le, fun x => ⟨(bS_lo (by simp)).star, (opN_star_le _).trans (bS_le x)⟩, by
  unfold bp; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, Complex.star_def, Complex.conj_conj]⟩
/-- `n_x` on spins -/
def nx (x : Site L) : SOp L := (bS L x)ᴴ * bS L x
lemma nx_lo (x : Site L) : Lo {x} (nx x : SOp L) := (bS_lo (by simp)).star.mul (bS_lo (by simp))
lemma nx_le (x : Site L) : opN (nx x : SOp L) ≤ 1 := (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bS_le _)) (opN_nonneg _) (bS_le _))
/-- density modes -/
def nq (q : Site L) : SOp L := ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi q x) • nx x
lemma nq_NP (q : Site L) : nq q ∈ NP L := ⟨fun x => conj (chi q x), nx, fun x => by rw [RCLike.norm_conj, chi_n1], fun x => ⟨nx_lo x, nx_le x⟩, rfl⟩
theorem instP : Inst (Spin L) (NP L) (Nn L)⁻¹ (bp (bS L) 0) := by
  have hN := Nn_pos (L := L)
  refine ⟨(inv_pos.mpr hN).le, ?_, ?_, bp_NP 0, bps_NP 0⟩
  · rintro M ⟨c, m, hc, hm, rfl⟩
    refine (opN_smul' _ _).trans ?_
    rw [nNi, inv_mul_le_iff₀ hN, mul_one]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => (opN_smul' _ _).trans (mul_le_one₀ (hc x) (opN_nonneg _) (hm x).2)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_N]
  · rintro M ⟨c, m, hc, hm, rfl⟩ M' ⟨c', m', hc', hm', rfl⟩
    refine ⟨((Nn L)⁻¹ : ℂ) • ∑ x, (c x * c' x) • ((1/2:ℂ) • brk (m x) (m' x)), ⟨fun x => c x * c' x, fun x => (1/2:ℂ) • brk (m x) (m' x), fun x => by rw [norm_mul]; exact mul_le_one₀ (hc x) (norm_nonneg _) (hc' x), fun x => ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact (((hm x).1.mul (hm' x).1).sub ((hm' x).1.mul (hm x).1)).smul _
    · refine (opN_smul' _ _).trans ?_
      have := brk_opN (m x) (m' x); have h2 := mul_le_one₀ (hm x).2 (opN_nonneg _) (hm' x).2
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]; linarith
    · have cm : ∀ x y, x ≠ y → brk (m x) (m' y) = 0 := fun x y h => by
        unfold brk; rw [(hm x).1.comm (hm' y).1 (by simpa using fun e => h e.symm), sub_self]
      have s1 : ∀ (A B : SOp L) (z w : ℂ), brk (z • A) (w • B) = (z * w) • brk A B := fun A B z w => by unfold brk; rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm w z, smul_sub]
      have e : brk (((Nn L)⁻¹ : ℂ) • ∑ x, c x • m x) (((Nn L)⁻¹ : ℂ) • ∑ x, c' x • m' x) = ((Nn L)⁻¹ : ℂ) • ((Nn L)⁻¹ : ℂ) • ∑ x, (c x * c' x) • brk (m x) (m' x) := by
        rw [s1, smul_smul]; congr 1
        rw [brk_suml]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [brk_sumr, Finset.sum_eq_single x]
        · exact s1 _ _ _ _
        · intro y _ hy; rw [s1, cm x y (Ne.symm hy), smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e, smul_comm ((2 * (Nn L)⁻¹ : ℝ) : ℂ)]; congr 1
      simp only [smul_comm _ (1/2:ℂ)]; rw [← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
/-- blocks -/
theorem blockP {X : Finset (Site L)} : ∀ (k : ℕ) {A : SOp L}, Lo X A → X.Nonempty → Q (NP L) (Nn L)⁻¹ k ((2 * X.card)^k * opN A) A
  | 0, A, _, _ => by rw [pow_zero, one_mul]; exact le_refl (opN A)
  | k+1, A, h, hX => by
    have hN := Nn_pos (L := L)
    have c1 : (1:ℝ) ≤ X.card := by exact_mod_cast hX.card_pos
    refine ⟨le_mul_of_one_le_left (opN_nonneg _) (one_le_pow₀ (by linarith)), ?_⟩
    rintro M ⟨c, m, hc, hm, rfl⟩
    have s1 : ∀ (B : SOp L) (z : ℂ), brk (z • B) A = z • brk B A := fun B z => by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    have e : brk (((Nn L)⁻¹ : ℂ) • ∑ x, c x • m x) A = ((Nn L)⁻¹ : ℂ) • ∑ x ∈ X, c x • brk (m x) A := by
      rw [s1, brk_suml, ← Finset.sum_subset (Finset.subset_univ X)]
      · simp only [s1]
      · intro y _ hy
        rw [s1]; unfold brk; rw [(hm y).1.comm h (by simpa using hy), sub_self, smul_zero]
    rw [e]
    have k0 : 0 ≤ (Nn L)⁻¹ := (inv_pos.mpr hN).le
    refine ((Q.sum X fun x hx => ((blockP k (A := brk (m x) A) ?_ hX).mono k0 (c' := (2 * X.card)^k * (2 * opN A)) ?_).smul (c x)).smul _).mono k0 ?_
    · have hs : ({x} : Finset (Site L)) ⊆ X := by simpa using hx
      exact (((hm x).1.mono hs).mul h).sub (h.mul ((hm x).1.mono hs))
    · refine mul_le_mul_of_nonneg_left ((brk_opN _ _).trans ?_) (by positivity)
      have := mul_le_mul_of_nonneg_right (hm x).2 (opN_nonneg A); linarith
    · rw [nNi]
      have : ∑ x ∈ X, ‖c x‖ * ((2 * (X.card:ℝ))^k * (2 * opN A)) ≤ X.card * ((2 * (X.card:ℝ))^k * (2 * opN A)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (by have := opN_nonneg A; positivity) (hc x)
      calc _ ≤ (Nn L)⁻¹ * (X.card * ((2 * (X.card:ℝ))^k * (2 * opN A))) := mul_le_mul_of_nonneg_left this k0
        _ = _ := by rw [pow_succ]; ring

/-! ## the Hamiltonian -/
lemma cardL : (∑ _e : Link L, (1:ℝ)) = 2 * Nn L := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, nsmul_eq_mul]; unfold Nn; push_cast; ring
/-- `H_X - μ ∑ n_x` -/
def Hm (L : ℕ) [NeZero L] (μ : ℝ) : SOp L := HX L - (μ:ℂ) • nS L
lemma nS_he : Herm (nS L) := by rw [nS_diag]; exact herm_diag _
lemma Hm_h (μ : ℝ) : Herm (Hm L μ) := HX_h.sub (nS_he.rsmul μ)
lemma nS_nx : nS L = ∑ x, nx x := rfl
lemma kNn : 0 ≤ (Nn L)⁻¹ := (inv_pos.mpr Nn_pos).le
theorem Hm_Q (k : ℕ) {μ : ℝ} (hμ : |μ| ≤ 1) : Q (NP L) (Nn L)⁻¹ k (3 * 4^k * Nn L) (Hm L μ) := by
  have e : Hm L μ = ∑ e : Link L, he e + (-(μ:ℂ)) • ∑ x, nx x := by unfold Hm; rw [HX_he, nS_nx, neg_smul, sub_eq_add_neg]
  rw [e]
  refine (((Q.sum Finset.univ fun i _ => (blockP k (he_lo i) ⟨i.fst, by simp [Link.set]⟩).mono kNn (c' := 4^k) ?_)).add
    ((Q.sum Finset.univ fun i _ => (blockP k (nx_lo i) ⟨i, by simp⟩).mono kNn (c' := 4^k) ?_).smul _)).mono kNn ?_
  · have h1 := set_card i; have h1' : ((Link.set i).card : ℝ) ≤ 2 := by exact_mod_cast h1
    have : (2 * ((Link.set i).card : ℝ))^k ≤ 4^k := pow_le_pow_left₀ (by positivity) (by linarith) k
    exact (mul_le_mul this (he_le i) (opN_nonneg _) (by positivity)).trans (by rw [mul_one])
  · have : (2 * ((({i} : Finset (Site L)).card : ℕ) : ℝ))^k ≤ 4^k := pow_le_pow_left₀ (by positivity) (by simp; norm_num) k
    exact (mul_le_mul this (nx_le i) (opN_nonneg _) (by positivity)).trans (by rw [mul_one])
  · have c := cardL (L := L)
    rw [show (∑ _i : Link L, (4:ℝ)^k) = 4^k * (2 * Nn L) by rw [← c, Finset.mul_sum]; simp, Finset.sum_const, nsmul_eq_mul, card_N, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hN := Nn_pos (L := L)
    have : |μ| * (Nn L * 4^k) ≤ 1 * (Nn L * 4^k) := mul_le_mul_of_nonneg_right hμ (by positivity)
    linarith
end P

/-! ## Functions of `P` and separation -/
section sep
/-- `g(B†B)` -/
def fnP {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (g : ℝ → ℝ) : Matrix n n ℂ := HI.fcal (Bᴴ * B) fun t => (g t : ℂ)
variable {n : Type} [Fintype n] [DecidableEq n]
lemma fnP_mul (B : Matrix n n ℂ) (g h : ℝ → ℝ) : fnP B g * fnP B h = fnP B fun t => g t * h t := by
  unfold fnP; rw [fcal_mul (P_he B)]; congr 1; funext t; push_cast; rfl
lemma fnP_h (B : Matrix n n ℂ) (g : ℝ → ℝ) : (fnP B g)ᴴ = fnP B g := by unfold fnP; rw [fcal_star (P_he B)]; congr 1; funext x; exact Complex.conj_ofReal _
lemma fnP_ext {B : Matrix n n ℂ} (h : opN B ≤ 1) {g g' : ℝ → ℝ} (e : ∀ t, 0 ≤ t → t ≤ 1 → g t = g' t) : fnP B g = fnP B g' :=
  fcal_ext (P_he B) fun i => by have := P_spec h i; show (g _ : ℂ) = g' _; rw [e _ this.1 this.2]
lemma fnP_le {B : Matrix n n ℂ} (h : opN B ≤ 1) {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (e : ∀ t, 0 ≤ t → t ≤ 1 → |g t| ≤ c) : opN (fnP B g) ≤ c :=
  opN_fcal (P_he B) _ hc fun i => by have := P_spec h i; rw [Complex.norm_real, Real.norm_eq_abs]; exact e _ this.1 this.2
lemma fnP_one (B : Matrix n n ℂ) : fnP B (fun _ => 1) = 1 := by unfold fnP; simp only [Complex.ofReal_one]; exact fcal_one (P_he B)
lemma fnP_zero (B : Matrix n n ℂ) : fnP B (fun _ => 0) = 0 := by have := fnP_mul B (fun _ => 0) (fun _ => 0); unfold fnP; rw [fcal_def (P_he B)]; simp
lemma fnP_sub (B : Matrix n n ℂ) (g h : ℝ → ℝ) : fnP B g - fnP B h = fnP B fun t => g t - h t := by
  unfold fnP; rw [fcal_def (P_he B), fcal_def (P_he B), fcal_def (P_he B), ← sub_mul, ← mul_sub, diagonal_sub]; congr 3; funext i; push_cast; rfl
/-- iterated brackets -/
lemma iterK {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) : ∀ K k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) (B : Matrix n n ℂ), Inst n 𝓜 κ B →
    ∀ (c : ℝ) (W : Matrix n n ℂ), Q 𝓜 κ (k + K) c W → Q 𝓜 κ k (C * (c * κ^K)) (iter (List.replicate K (fnP B ψ)) W)
  | 0, k => ⟨1, zero_le_one, fun n _ _ 𝓜 κ B I c W h => by simpa [iter] using h⟩
  | K+1, k => by
    obtain ⟨C, hC, h1⟩ := iterK hψ K (k+1)
    obtain ⟨C', hC', h2⟩ := fnQ hψ k
    refine ⟨C' * C, by positivity, fun n _ _ 𝓜 κ B I c W h => ?_⟩
    have e : iter (List.replicate (K+1) (fnP B ψ)) W = brk (fnP B ψ) (iter (List.replicate K (fnP B ψ)) W) := by rw [List.replicate_succ]; rfl
    rw [e]
    have := (h2 n 𝓜 κ B I).2 _ _ (h1 n 𝓜 κ B I c W (by rwa [show k + 1 + K = k + (K + 1) by ring]))
    exact this.mono I.k0 (le_of_eq (by rw [pow_succ]; ring))
/-- **(H7)** -/
theorem sepQ {φ φ' : ℝ → ℝ} {c0 : ℝ} (h0 : 0 < c0) (h : ∀ s ∈ Function.support φ, ∀ t ∈ Function.support φ', c0 ≤ |s - t|)
    (b : ∀ t, 0 ≤ t → t ≤ 1 → |φ t| ≤ 1) (b' : ∀ t, 0 ≤ t → t ≤ 1 → |φ' t| ≤ 1) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) (B : Matrix n n ℂ), Inst n 𝓜 κ B →
    ∀ (c : ℝ) (W : Matrix n n ℂ), Q 𝓜 κ K c W → opN (fnP B φ * W * fnP B φ') ≤ C * (c * κ^K) := by
  obtain ⟨ψ, sm, hψ⟩ := cutoff h0 h
  obtain ⟨C, hC, h1⟩ := iterK sm K 0
  refine ⟨C, hC, fun n _ _ 𝓜 κ B I c W hW => ?_⟩
  have B1 := I.le B I.b
  have a1 : fnP B φ * fnP B ψ = 0 := by
    rw [fnP_mul, ← fnP_zero B]; refine fnP_ext B1 fun t t0 t1 => ?_
    by_cases z : φ t = 0
    · rw [z, zero_mul]
    · rw [(hψ t t0 t1).1 z, mul_zero]
  have a2 : fnP B ψ * fnP B φ' = fnP B φ' := by
    rw [fnP_mul]; refine fnP_ext B1 fun t t0 t1 => ?_
    by_cases z : φ' t = 0
    · rw [z, mul_zero]
    · rw [(hψ t t0 t1).2 z, one_mul]
  have s := sep a1 a2 K W
  have q := (h1 n 𝓜 κ B I c W (by simpa using hW)).op
  have e : fnP B φ * W * fnP B φ' = ((-1:ℂ))^K • (fnP B φ * iter (List.replicate K (fnP B ψ)) W * fnP B φ') := by
    rw [s, smul_smul, ← mul_pow]; norm_num
  rw [e]
  refine (opN_smul' _ _).trans ?_
  rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (opN_mul _ _).trans ((mul_le_mul ((opN_mul _ _).trans (mul_le_mul (fnP_le B1 zero_le_one b) q (opN_nonneg _) zero_le_one)) (fnP_le B1 zero_le_one b') (opN_nonneg _) ?_).trans (by rw [one_mul, mul_one]))
  have := (opN_nonneg _).trans q; linarith
end sep
end FH.HX
#print axioms FH.HX.instP
#print axioms FH.HX.Hm_Q
#print axioms FH.HX.sepQ
