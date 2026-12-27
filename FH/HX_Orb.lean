/-
FH.HX_Orb: orbits `e^{itH}B e^{-itH}` of local operators for Lemma I.15: growth of iterated commutators uniform in the torus, `tail`; second-order Taylor bound for both signs.
-/
import FH.HX_Lo
import FH.HX_Tay

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section Gen
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
lemma Et_add (h : Skew S) (s t : ℝ) : Et S (s + t) = Et S s * Et S t := by
  rw [Et_eq h, Et_eq h, Et_eq h]
  set V := eU _ (Kh h)
  have hV : Vᴴ * V = 1 := eU_mul' _ _
  have : ∀ D D' : Matrix n n ℂ, V * D * Vᴴ * (V * D' * Vᴴ) = V * (D * D') * Vᴴ := fun D D' => by
    calc _ = V * D * (Vᴴ * V) * D' * Vᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hV, mul_one]; simp only [mul_assoc]
  rw [this, diagonal_mul_diagonal]; congr 3; funext i; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma Et_neg (h : Skew S) (t : ℝ) : Et (-S) t = Et S (-t) := by unfold Et; congr 1; push_cast; rw [smul_neg, neg_smul]
lemma cj_Et_add (h : Skew S) (s t : ℝ) (B : Matrix n n ℂ) : cj (Et S (s + t)) B = cj (Et S s) (cj (Et S t) B) := by
  rw [Et_add h]; unfold cj; rw [conjTranspose_mul]; simp only [mul_assoc]
lemma Et_S (h : Skew S) (t : ℝ) (B : Matrix n n ℂ) : brk S (cj (Et S t) B) = cj (Et S t) (brk S B) := by
  have c : S * Et S t = Et S t * S := (fcal_comm (Kh (h.rsmul t)) (fun t => Complex.exp (Complex.I * t)) (B := S) (by rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc])).symm
  have c' : (Et S t)ᴴ * S = S * (Et S t)ᴴ := by
    have := congrArg conjTranspose c; rw [conjTranspose_mul, conjTranspose_mul, show Sᴴ = -S from h, mul_neg, neg_mul] at this; exact neg_injective this
  unfold brk cj; rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, c]; congr 1; · simp only [mul_assoc]
  rw [mul_assoc (Et S t * B), c']; simp only [mul_assoc]
/-- Taylor to second order, both signs of `u` -/
lemma tayB2 (h : Skew S) (B : Matrix n n ℂ) (u : ℝ) : opN (cj (Et S u) B - B - (u:ℂ) • brk S B) ≤ u^2 * opN (brk S (brk S B)) := by
  have hs : Skew (-S) := by unfold Skew at *; rw [conjTranspose_neg, h]
  have key : ∀ (S : Matrix n n ℂ), Skew S → ∀ u : ℝ, 0 ≤ u → opN (cj (Et S u) B - B - (u:ℂ) • brk S B) ≤ u^2 * opN (brk S (brk S B)) := fun S h u hu => by
    have t := taylor h 2 B u hu
    have e : tay S B 2 u = B + (u:ℂ) • brk S B := by unfold tay; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [adn]
    rw [e, ← sub_sub] at t; refine t.trans ?_
    have := mul_nonneg (sq_nonneg u) (opN_nonneg (brk S (brk S B)))
    show u^2 / ((2:ℕ).factorial:ℝ) * opN (brk S (brk S B)) ≤ _; norm_num; nlinarith
  rcases le_total 0 u with hu | hu
  · exact key S h u hu
  · have := key (-S) hs (-u) (by linarith)
    have b1 : ∀ B : Matrix n n ℂ, brk (-S) B = -brk S B := fun B => by unfold brk; noncomm_ring
    have b2 : ∀ B : Matrix n n ℂ, brk S (-B) = -brk S B := fun B => by unfold brk; noncomm_ring
    rw [Et_neg h, neg_neg, b1, b1, b2, neg_neg, neg_sq] at this
    rwa [show ((-u:ℝ):ℂ) • -brk S B = (u:ℂ) • brk S B by push_cast; rw [neg_smul_neg]] at this
lemma tayB1 (h : Skew S) (B : Matrix n n ℂ) (u : ℝ) : opN (cj (Et S u) B - B) ≤ |u| * opN (brk S B) := by
  have hs : Skew (-S) := by unfold Skew at *; rw [conjTranspose_neg, h]
  have key : ∀ (S : Matrix n n ℂ), Skew S → ∀ u : ℝ, 0 ≤ u → opN (cj (Et S u) B - B) ≤ u * opN (brk S B) := fun S h u hu => by
    have t := taylor h 1 B u hu
    have e : tay S B 1 u = B := by unfold tay; rw [Finset.sum_range_one]; simp [adn]
    rw [e] at t; simpa [adn] using t
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact key S h u hu
  · have := key (-S) hs (-u) (by linarith)
    have b1 : brk (-S) B = -brk S B := by unfold brk; noncomm_ring
    rw [Et_neg h, neg_neg, b1] at this; rw [abs_of_nonpos hu]
    exact this.trans (mul_le_mul_of_nonneg_left (opN_neg _) (by linarith))
end Gen

variable {L : ℕ} [NeZero L]
/-- `iH_X` -/
def iH (L : ℕ) [NeZero L] : SOp L := Complex.I • HX L
lemma iH_sk : Skew (iH L) := by unfold Skew iH; rw [conjTranspose_smul, show (HX L)ᴴ = HX L from HX_h]; simp
lemma iH_brk (A : SOp L) : brk (iH L) A = Complex.I • DD A := by unfold brk iH DD brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
/-- sum of local terms with at most `s` sites and total norm at most `M` -/
def Tc (s : ℕ) (M : ℝ) (A : SOp L) : Prop := ∃ (ι : Type) (_ : Fintype ι) (X : ι → Finset (Site L)) (F : ι → SOp L), A = ∑ i, F i ∧ (∀ i, Lo (X i) (F i) ∧ (X i).card ≤ s) ∧ ∑ i, opN (F i) ≤ M
lemma Tc.of {X : Finset (Site L)} {A : SOp L} (h : Lo X A) {s : ℕ} (hs : X.card ≤ s) : Tc s (opN A) A := ⟨Unit, inferInstance, fun _ => X, fun _ => A, by simp, fun _ => ⟨h, hs⟩, by simp⟩
lemma Tc.le {s : ℕ} {M : ℝ} {A : SOp L} (h : Tc s M A) : opN A ≤ M := by
  obtain ⟨ι, _, X, F, rfl, _, h⟩ := h; exact (opN_sum _ _).trans h
lemma Tc.step {s : ℕ} {M : ℝ} {A : SOp L} (h : Tc s M A) : Tc (s + 1) (8 * s * M) (brk (iH L) A) := by
  classical
  obtain ⟨ι, _, X, F, rfl, h1, h2⟩ := h
  refine ⟨ι × Link L, inferInstance, fun p => if p.2 ∈ eX' (X p.1) then X p.1 ∪ Link.set p.2 else ∅, fun p => if p.2 ∈ eX' (X p.1) then Complex.I • brk (he p.2) (F p.1) else 0, ?_, ?_, ?_⟩
  · rw [iH_brk]; unfold DD; rw [brk_sumr, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Complex.I • DD (F i) = _
    rw [DD_eq (h1 i).1, Finset.smul_sum, ← Finset.sum_filter]; congr 1; ext e; simp
  · rintro ⟨i, e⟩; dsimp only; split_ifs with he'
    · refine ⟨((((he_lo e).mono Finset.subset_union_right).brk ((h1 i).1.mono Finset.subset_union_left))).smul _, ?_⟩
      have hm : ¬ Disjoint e.set (X i) := by simpa [eX'] using he'
      have h3 : 1 ≤ (X i ∩ Link.set e).card := Finset.card_pos.mpr (by rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hm)
      have h4 := Finset.card_union_add_card_inter (X i) (Link.set e); have := set_card e; have := (h1 i).2; omega
    · exact ⟨Lo.zero, by simp⟩
  · rw [Fintype.sum_prod_type]
    have : ∀ i, ∑ e : Link L, opN (if e ∈ eX' (X i) then Complex.I • brk (he e) (F i) else 0) ≤ 8 * s * opN (F i) := fun i => by
      have a : ∀ e : Link L, opN (if e ∈ eX' (X i) then Complex.I • brk (he e) (F i) else 0) ≤ if e ∈ eX' (X i) then 2 * opN (F i) else 0 := fun e => by
        split_ifs
        · refine (opN_smul' _ _).trans ?_; rw [Complex.norm_I, one_mul]
          exact (brk_opN _ _).trans (by have := he_le e; have := opN_nonneg (F i); nlinarith)
        · rw [opN_zero']
      refine (Finset.sum_le_sum fun e _ => a e).trans ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have b := eX_card (X i); have c : ((X i).card:ℝ) ≤ s := by exact_mod_cast (h1 i).2
      have := opN_nonneg (F i); nlinarith
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
lemma Tc.iter {s : ℕ} : ∀ (N : ℕ) {j : ℕ} {M : ℝ} {A : SOp L}, Tc (s + j) M A → 0 ≤ M → opN (adn (iH L) N A) * ((s + j).choose j * j.factorial : ℕ) ≤ 8^N * M * ((s + j + N).choose (j + N) * (j + N).factorial : ℕ) := by
  intro N; induction N with
  | zero => intro j M A h _; simp only [adn, pow_zero, one_mul, add_zero]; exact mul_le_mul_of_nonneg_right h.le (by positivity)
  | succ N ih =>
    intro j M A h hM
    have h2 : Tc (s + (j+1)) (8 * (s + j : ℕ) * M) (brk (iH L) A) := h.step
    have k := ih h2 (by positivity)
    have e : ((s + (j+1)).choose (j+1) * (j+1).factorial : ℕ) = (s + j + 1) * ((s + j).choose j * j.factorial) := by
      have := Nat.succ_mul_choose_eq (s + j) j
      rw [Nat.factorial_succ]; calc _ = ((s+j).succ.choose j.succ * j.succ) * j.factorial := by simp only [Nat.succ_eq_add_one, add_assoc]; ring
        _ = _ := by rw [← this, Nat.succ_eq_add_one]; ring
    show opN (adn (iH L) N (brk (iH L) A)) * _ ≤ _
    rw [e, show s + (j+1) + N = s + j + (N+1) by ring, show j + 1 + N = j + (N+1) by ring] at k
    set P := ((s + j + (N+1)).choose (j + (N+1)) * (j + (N+1)).factorial : ℕ)
    set Q := ((s + j).choose j * j.factorial : ℕ)
    push_cast at k ⊢
    have z := opN_nonneg (adn (iH L) N (brk (iH L) A))
    have k2 : (((s:ℝ) + j) + 1) * (opN (adn (iH L) N (brk (iH L) A)) * Q) ≤ (((s:ℝ) + j) + 1) * (8^(N+1) * M * P) := by
      calc _ = opN (adn (iH L) N (brk (iH L) A)) * ((s + j + 1) * Q) := by ring
        _ ≤ _ := k
        _ = ((s:ℝ) + j) * (8^(N+1) * M * P) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact le_of_mul_le_mul_left k2 (by positivity)
/-- Taylor remainder of a local operator for `|t| ≤ 1/64`, uniform in `L` -/
theorem rem {X : Finset (Site L)} {A : SOp L} (h : Lo X A) {s : ℕ} (hs : X.card ≤ s) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/64) : opN (cj (Et (iH L) t) A - tay (iH L) A N t) ≤ 2^s * (1/4)^N * opN A := by
  refine (taylor iH_sk N A t ht).trans ?_
  have k := Tc.iter (s := s) (j := 0) N (Tc.of h (by simpa using hs)) (opN_nonneg A)
  simp only [add_zero, Nat.choose_zero_right, Nat.factorial_zero, mul_one, Nat.cast_one, zero_add] at k
  have c : ((s + N).choose N : ℝ) ≤ 2^(s+N) := by exact_mod_cast Nat.choose_le_two_pow _ _
  have f : (0:ℝ) < N.factorial := by positivity
  have a := opN_nonneg A
  push_cast at k
  calc _ ≤ t^N / N.factorial * (8^N * opN A * ((s+N).choose N * N.factorial)) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = t^N * 8^N * opN A * (s+N).choose N := by field_simp
    _ ≤ (1/64)^N * 8^N * opN A * 2^(s+N) := mul_le_mul (by gcongr) c (by positivity) (by positivity)
    _ = 2^s * ((1/64)^N * 8^N * 2^N) * opN A := by rw [pow_add]; ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
#print axioms rem
end FH.HX
