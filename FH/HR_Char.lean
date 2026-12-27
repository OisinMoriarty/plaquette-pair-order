/-
FH.HR_Char (second encoding of Parts H, I): characters of the torus, inversion of (I1), the current in Fourier form (I6) = (H23),
and grid counting.  Used in FH/HR_Wedge.lean.
-/
import FH.HR_Rho

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

section Om
variable {L : ℕ} [NeZero L]
/-- `e^{2πi m/L}` -/
def omz (L : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m / L))
lemma omz_add (m k : ℤ) : omz L (m + k) = omz L m * omz L k := by
  unfold omz; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma Lne : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
lemma omz_mul (k : ℤ) : omz L (L * k) = 1 := by
  unfold omz; rw [Complex.exp_eq_one_iff]; refine ⟨k, ?_⟩; push_cast; field_simp [Lne (L := L)]
lemma omz_congr {m k : ℤ} (h : (m : ZMod L) = k) : omz L m = omz L k := by
  have h2 : (L:ℤ) ∣ m - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
  obtain ⟨j, hj⟩ := h2
  rw [show m = k + L * j by linarith, omz_add, omz_mul, mul_one]
lemma omz_one_iff {m : ℤ} : omz L m = 1 ↔ (m : ZMod L) = 0 := by
  constructor
  · intro h
    unfold omz at h; rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h1 : (m:ℂ) / L = n := by
      apply mul_left_cancel₀ hpi; rw [hn]; ring
    rw [div_eq_iff (Lne (L := L))] at h1
    have h2 : m = n * L := by exact_mod_cast h1
    rw [h2]; simp
  · intro h; rw [omz_congr (k := 0) (by rw [h]; simp)]; simp [omz]
/-- character on `ZMod L` -/
def om (k : ZMod L) : ℂ := omz L k.val
lemma om_int (m : ℤ) : om (m : ZMod L) = omz L m := by
  unfold om; apply omz_congr; simp
lemma om_add (a b : ZMod L) : om (a + b) = om a * om b := by
  unfold om; rw [← omz_add]; apply omz_congr; simp
lemma om_one_iff (a : ZMod L) : om a = 1 ↔ a = 0 := by unfold om; rw [omz_one_iff]; simp
lemma om_zero : om (0 : ZMod L) = 1 := (om_one_iff 0).mpr rfl
lemma om_conj (a : ZMod L) : conj (om a) = om (-a) := by
  have h1 : om a * conj (om a) = 1 := by
    rw [Complex.mul_conj]
    have : Complex.normSq (om a) = 1 := by
      unfold om omz
      rw [Complex.normSq_eq_norm_sq, show (2 * Real.pi * Complex.I * (((a.val:ℤ):ℂ) / L) : ℂ) = ((2 * Real.pi * (a.val / L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [this]; norm_num
  have h2 : om a * om (-a) = 1 := by rw [← om_add, add_neg_cancel, om_zero]
  have h3 : om a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact mul_left_cancel₀ h3 (h1.trans h2.symm)
lemma exp_mom (k x : ZMod L) : Complex.exp (Complex.I * ((mom L k * x.val : ℝ) : ℂ)) = om (k * x) := by
  have : om (k * x) = om (((rep L k * x.val : ℤ)) : ZMod L) := by congr 1; push_cast; rw [rep_cast]; simp
  rw [this, om_int]; unfold omz mom; congr 1; push_cast; ring
/-- `q·x` in `ZMod L` -/
def dt (q x : Site L) : ZMod L := q.1 * x.1 + q.2 * x.2
lemma chi_om (q x : Site L) : chi q x = om (dt q x) := by
  unfold chi pdot dt; rw [om_add, ← exp_mom, ← exp_mom, ← Complex.exp_add]; congr 1
  unfold pj co; push_cast; simp; ring
lemma chi_add (q x y : Site L) : chi q (x + y) = chi q x * chi q y := by
  rw [chi_om, chi_om, chi_om, ← om_add]; congr 1; unfold dt; simp only [Prod.fst_add, Prod.snd_add]; ring
lemma chi_add' (q k x : Site L) : chi (q + k) x = chi q x * chi k x := by
  rw [chi_om, chi_om, chi_om, ← om_add]; congr 1; unfold dt; simp only [Prod.fst_add, Prod.snd_add]; ring
lemma chi_conj (q x : Site L) : conj (chi q x) = chi q (-x) := by
  rw [chi_om, chi_om, om_conj]; congr 1; unfold dt; simp only [Prod.fst_neg, Prod.snd_neg]; ring
lemma chi_unit (q x : Site L) : conj (chi q x) * chi q x = 1 := by
  rw [chi_conj, ← chi_add, neg_add_cancel, chi_om]; unfold dt; simp [om_zero]
lemma chi_zero (q : Site L) : chi q 0 = 1 := by rw [chi_om]; unfold dt; simp [om_zero]
lemma dt_e1 (q : Site L) (j : Bool) : dt q (e1 L j) = co q j := by unfold dt e1 co; cases j <;> simp
lemma dt_e1' (x : Site L) (j : Bool) : dt (e1 L j) x = co x j := by unfold dt e1 co; cases j <;> simp
lemma co_ext {q k : Site L} (h : ∀ j, co q j = co k j) : q = k := Prod.ext (h false) (h true)
/-- characters separate momenta -/
lemma chi_sep {q k : Site L} (h : ∀ x, chi q x = chi k x) : q = k := by
  refine co_ext fun j => ?_
  have h1 := h (e1 L j)
  rw [chi_om, chi_om, dt_e1, dt_e1] at h1
  have h2 : om (co q j + -co k j) = 1 := by rw [om_add, h1, ← om_add, add_neg_cancel, om_zero]
  have := (om_one_iff _).mp h2
  rwa [← sub_eq_add_neg, sub_eq_zero] at this
lemma card_site : (Fintype.card (Site L) : ℂ) = (Nn L : ℂ) := by
  rw [Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
lemma chi_sum_q (x : Site L) : ∑ q : Site L, chi q x = if x = 0 then (Nn L : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp only [chi_zero]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_site]
  · have : ∃ j, co x j ≠ 0 := by
      by_contra hc; push_neg at hc; exact h (co_ext fun j => by rw [hc j]; unfold co; simp)
    obtain ⟨j, hj⟩ := this
    have h1 : ∑ q : Site L, chi q x = ∑ q : Site L, chi (q + e1 L j) x := (Equiv.sum_comp (Equiv.addRight (e1 L j)) fun q => chi q x).symm
    simp only [chi_add'] at h1
    rw [← Finset.sum_mul, chi_om (e1 L j), dt_e1'] at h1
    have h2 : (∑ q : Site L, chi q x) * (om (co x j) - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd ((om_one_iff _).mp (sub_eq_zero.mp h3)) hj
lemma chi_symm (q x : Site L) : chi q x = chi x q := by rw [chi_om, chi_om]; congr 1; unfold dt; ring
lemma chi_sum_x (q : Site L) : ∑ x : Site L, chi q x = if q = 0 then (Nn L : ℂ) else 0 := by
  simp only [chi_symm q]; exact chi_sum_q q
lemma NnC : (Nn L : ℂ) ≠ 0 := by unfold Nn; push_cast; exact pow_ne_zero _ Lne
lemma Nn_pos : 0 < Nn L := by unfold Nn; have := NeZero.pos L; positivity
/-- `sin q_j` from the character -/
lemma sin_chi (q : Site L) (j : Bool) : ((Real.sin (pj q j) : ℝ) : ℂ) * (2 * Complex.I) = chi q (e1 L j) - conj (chi q (e1 L j)) := by
  have h : chi q (e1 L j) = Complex.exp (((pj q j : ℝ):ℂ) * Complex.I) := by
    rw [chi_om, dt_e1]
    have : om (co q j) = omz L (rep L (co q j)) := by rw [← om_int, rep_cast]
    rw [this]; unfold omz pj mom; congr 1; push_cast; ring
  rw [h, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sin, Complex.sin, neg_mul, mul_neg]
  ring_nf; rw [Complex.I_sq]; ring
end Om

section Four
variable {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ)
/-- inversion of (I1) -/
theorem bp_inv (x : Site L) : b x = ∑ q, chi q x • bp b q := by
  have h1 : ∀ q, chi q x • bp b q = ∑ y, (((Nn L)⁻¹ : ℂ) * chi q (x - y)) • b y := by
    intro q; unfold bp; rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, show conj (chi q y) = chi q (-y) from chi_conj q y, sub_eq_add_neg, chi_add]; congr 1; ring
  simp only [h1]; rw [Finset.sum_comm, Finset.sum_eq_single x]
  · rw [← Finset.sum_smul, ← Finset.mul_sum, sub_self, chi_sum_q, if_pos rfl, inv_mul_cancel₀ NnC, one_smul]
  · intro y _ hy; rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, if_neg (sub_ne_zero.mpr (Ne.symm hy)), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- `∑_x b_{x}† ⊗ b_{x+a} = N ∑_q e^{iqa} b_q† ⊗ b_q` -/
lemma hop_four (f g : Matrix C C ℂ → Matrix C C ℂ → Matrix (C × C) (C × C) ℂ)
    (B : Matrix C C ℂ → Matrix C C ℂ → Matrix (C × C) (C × C) ℂ)
    (hl : ∀ (s : Finset (Site L)) (F : Site L → Matrix C C ℂ) (c : Site L → ℂ) G, B (∑ i ∈ s, c i • F i) G = ∑ i ∈ s, conj (c i) • B (F i) G)
    (hr : ∀ (s : Finset (Site L)) (F : Site L → Matrix C C ℂ) (c : Site L → ℂ) G, B G (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • B G (F i)) (a a' : Site L) :
    ∑ x, B (b (x + a)) (b (x + a')) = (Nn L : ℂ) • ∑ q, (conj (chi q a) * chi q a') • B (bp b q) (bp b q) := by
  have h1 : ∀ x, B (b (x + a)) (b (x + a')) = ∑ q, ∑ k, (chi (k - q) x * (conj (chi q a) * chi k a')) • B (bp b q) (bp b k) := by
    intro x
    rw [bp_inv b (x + a), bp_inv b (x + a'), hl]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]; congr 1
    rw [chi_add, chi_add, map_mul, sub_eq_add_neg, chi_add', show chi (-q) x = conj (chi q x) by
      rw [chi_conj, chi_om, chi_om]; congr 1; unfold dt; simp only [Prod.fst_neg, Prod.snd_neg]; ring]
    ring
  simp only [h1]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single q]
  · rw [← Finset.sum_smul, ← Finset.sum_mul, sub_self, chi_sum_x, if_pos rfl, smul_smul]
  · intro k _ hk; rw [← Finset.sum_smul, ← Finset.sum_mul, chi_sum_x, if_neg (sub_ne_zero.mpr hk), zero_mul, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma kron_l (s : Finset (Site L)) (F : Site L → Matrix C C ℂ) (c : Site L → ℂ) (G : Matrix C C ℂ) :
    (∑ i ∈ s, c i • F i)ᴴ ⊗ₖ G = ∑ i ∈ s, conj (c i) • ((F i)ᴴ ⊗ₖ G) := by
  ext i j; rw [Matrix.sum_apply]; simp only [kroneckerMap_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
lemma kron_r (s : Finset (Site L)) (F : Site L → Matrix C C ℂ) (c : Site L → ℂ) (G : Matrix C C ℂ) :
    Gᴴ ⊗ₖ (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • (Gᴴ ⊗ₖ F i) := by
  ext i j; rw [Matrix.sum_apply]; simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
lemma kron_l' (s : Finset (Site L)) (F : Site L → Matrix C C ℂ) (c : Site L → ℂ) (G : Matrix C C ℂ) :
    G ⊗ₖ (∑ i ∈ s, c i • F i)ᴴ = ∑ i ∈ s, conj (c i) • (G ⊗ₖ (F i)ᴴ) := by
  ext i j; rw [Matrix.sum_apply]; simp only [kroneckerMap_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp; ring
lemma kron_r' (s : Finset (Site L)) (F : Site L → Matrix C C ℂ) (c : Site L → ℂ) (G : Matrix C C ℂ) :
    (∑ i ∈ s, c i • F i) ⊗ₖ Gᴴ = ∑ i ∈ s, c i • (F i ⊗ₖ Gᴴ) := by
  ext i j; rw [Matrix.sum_apply]; simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
/-- `b_q† ⊗ b_q + b_q ⊗ b_q†` -/
def TO (q : Site L) : Matrix (C × C) (C × C) ℂ := (bp b q)ᴴ ⊗ₖ bp b q + bp b q ⊗ₖ (bp b q)ᴴ
/-- **(I6) = (H23)** -/
theorem I6 (j : Bool) : Jj b j = -((2 * Nn L : ℝ) : ℂ) • ∑ q, ((Real.sin (pj q j) : ℝ) : ℂ) • TO b q := by
  have e : ∀ x, Je b (x, j) = Complex.I • ((b (x + 0))ᴴ ⊗ₖ b (x + e1 L j) + b (x + e1 L j) ⊗ₖ (b (x + 0))ᴴ
      - (b (x + e1 L j))ᴴ ⊗ₖ b (x + 0) - b (x + 0) ⊗ₖ (b (x + e1 L j))ᴴ) := by
    intro x; unfold Je l1 l2 Link.fst Link.snd
    simp only [add_zero, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1; abel
  have h1 := hop_four b (fun A _ => A ⊗ₖ A) (fun A _ => A ⊗ₖ A) (fun A B => Aᴴ ⊗ₖ B) kron_l kron_r
  have h2 := hop_four b (fun A _ => A ⊗ₖ A) (fun A _ => A ⊗ₖ A) (fun A B => B ⊗ₖ Aᴴ) kron_l' kron_r'
  unfold Jj; simp only [e]
  rw [← Finset.smul_sum]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1 0 (e1 L j), h2 0 (e1 L j), h1 (e1 L j) 0, h2 (e1 L j) 0]
  simp only [chi_zero, map_one, one_mul, mul_one]
  rw [← smul_add, ← Finset.sum_add_distrib, sub_sub, ← smul_add, ← Finset.sum_add_distrib, ← smul_sub, ← Finset.sum_sub_distrib, smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold TO
  rw [← smul_add, ← smul_add, ← sub_smul, ← sin_chi, smul_smul, smul_smul]; congr 1
  push_cast; ring_nf; rw [Complex.I_sq]; ring
end Four

section Count
variable {L : ℕ} [NeZero L]
lemma rep_inj {k l : ZMod L} (h : rep L k = rep L l) : k = l := by rw [← rep_cast k, h, rep_cast]
/-- at most `u²N` grid points with `u/2 < |p|_∞ ≤ u` -/
theorem shell_card {u : ℝ} (hu : 0 < u) (s : Finset (Site L)) (hs : ∀ p ∈ s, u/2 < pinf p ∧ pinf p ≤ u) : (s.card : ℝ) ≤ u^2 * Nn L := by
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hpi := Real.two_le_pi
  set M : ℝ := u * L / (2 * Real.pi) with hM
  have hM0 : 0 < M := by positivity
  have hr : ∀ p ∈ s, ∀ j, |(rep L (co p j) : ℝ)| ≤ M := by
    intro p hp j
    have h1 : |pj p j| ≤ u := le_trans (by unfold pinf; cases j; exacts [le_max_left _ _, le_max_right _ _]) (hs p hp).2
    unfold pj mom at h1
    rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2 * Real.pi by positivity), abs_of_pos hL, div_le_iff₀ hL] at h1
    rw [hM, le_div_iff₀ (by positivity)]; linarith
  by_cases hM1 : M < 1
  · have : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
      have hz : ∀ j, rep L (co p j) = 0 := by
        intro j; have := (hr p hp j).trans_lt hM1
        have h2 : |rep L (co p j)| < 1 := by exact_mod_cast this
        exact Int.abs_lt_one_iff.mp h2
      have : pinf p = 0 := by
        have : ∀ j, pj p j = 0 := fun j => by unfold pj mom; rw [hz j]; simp
        unfold pinf; rw [this, this]; simp
      have h3 := (hs p hp).1; rw [this] at h3; linarith
    rw [this]; simp; unfold Nn; positivity
  · push_neg at hM1
    set m : ℤ := ⌊M⌋ with hm
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hM0.le
    have hmap : ∀ p ∈ s, (rep L p.1, rep L p.2) ∈ (Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m) := by
      intro p hp
      have : ∀ j, rep L (co p j) ∈ Finset.Icc (-m) m := by
        intro j
        have h1 : |rep L (co p j)| ≤ m := Int.le_floor.mpr (by exact_mod_cast hr p hp j)
        rw [Finset.mem_Icc]; exact abs_le.mp h1
      exact Finset.mem_product.mpr ⟨this false, this true⟩
    have hinj : Set.InjOn (fun p : Site L => (rep L p.1, rep L p.2)) s := by
      intro p _ q _ h; obtain ⟨a, b⟩ := Prod.ext_iff.mp h; exact Prod.ext (rep_inj a) (rep_inj b)
    have hc := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.card_product, Int.card_Icc] at hc
    have hc' : (s.card : ℝ) ≤ (2 * M + 1)^2 := by
      have e : (((m + 1 - -m).toNat : ℕ) : ℝ) = 2 * m + 1 := by
        have : (((m + 1 - -m).toNat : ℕ) : ℤ) = 2 * m + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
        exact_mod_cast this
      have h1 : (s.card : ℝ) ≤ (2 * (m:ℝ) + 1) * (2 * m + 1) := by rw [← e]; exact_mod_cast hc
      have h2 : (m:ℝ) ≤ M := Int.floor_le M
      have h3 : (0:ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith
    have h4 : (2 * M + 1)^2 ≤ 9 * M^2 := by nlinarith
    have h5 : u^2 * Nn L = (2 * Real.pi)^2 * M^2 := by rw [hM]; unfold Nn; field_simp
    have h6 : (9:ℝ) ≤ (2 * Real.pi)^2 := by nlinarith
    rw [h5]; exact hc'.trans (h4.trans (mul_le_mul_of_nonneg_right h6 (sq_nonneg M)))
end Count
#print axioms I6
#print axioms shell_card
end FH.HR
