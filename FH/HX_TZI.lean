/-
FH.HX_TZI: a locality bound for `e^{tS} A e^{-tS}`, `S = ∑ s_i` skew, from one differential inequality: the commutator with a fixed operator `F` stays bounded
(`lr_fam`, `lr`); change of the generator (`duhG`). Used for Lemma G.1.
-/
import FH.HX_Tay
import FH.HX_Int
import FH.HX_TZH

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

variable {n : Type} [Fintype n] [DecidableEq n]
/-- mean value inequality -/
lemma mvt {F F' : ℝ → Matrix n n ℂ} (hd : ∀ t, HD F (F' t) t) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hb : ∀ x, 0 ≤ x → x ≤ t → opN (F' x) ≤ c) : opN (F t - F 0) ≤ c * t := by
  refine opN_form (by positivity) fun v w => ?_
  let f : ℝ → ℝ := fun t => (Inner.inner ℂ v (act (F t) w) : ℂ).re
  have fd : ∀ t, HasDerivAt f (Inner.inner ℂ v (act (F' t) w) : ℂ).re t := fun t => form_der (hd t) v w
  have key := Convex.image_sub_le_mul_sub_of_deriv_le (D := Set.Icc 0 t) (convex_Icc 0 t) (f := f) (C := c * (‖v‖ * ‖w‖))
    (fun x _ => (fd x).continuousAt.continuousWithinAt) (fun x _ => (fd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Icc] at hx; rw [(fd x).deriv]
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have := (norm_act_le (F' x) w).trans (mul_le_mul_of_nonneg_right (hb x hx.1.le hx.2.le) (norm_nonneg w))
      calc ‖v‖ * ‖act (F' x) w‖ ≤ ‖v‖ * (c * ‖w‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring)
    0 (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
  have e : (Inner.inner ℂ v (act (F t - F 0) w) : ℂ).re = f t - f 0 := by rw [act_sub, inner_sub_right, Complex.sub_re]
  rw [e]; linarith
/-- absorbing -/
lemma boot' {ι : Type*} (G : ι → ℝ) {P : ι → Prop} {M0 φ : ℝ} (h0 : ∀ i, P i → G i ≤ M0) (hM : 0 ≤ M0) (hφ : 0 ≤ φ)
    (hs : ∀ M, 0 ≤ M → (∀ i, P i → G i ≤ M) → ∀ i, P i → G i ≤ φ + M / 2) : ∀ i, P i → G i ≤ 2 * φ := by
  let V : Set ℝ := {M | 0 ≤ M ∧ ∀ i, P i → G i ≤ M}
  have ne : V.Nonempty := ⟨M0, hM, h0⟩
  have bd : BddBelow V := ⟨0, fun M h => h.1⟩
  have a : ∀ M ∈ V, sInf V ≤ φ + M / 2 := fun M h => csInf_le bd ⟨by linarith [h.1], hs M h.1 h.2⟩
  have b : 2 * (sInf V - φ) ≤ sInf V := le_csInf ne fun M h => by linarith [a M h]
  intro i hi
  have c : G i ≤ sInf V := le_csInf ne fun M h => h.2 i hi
  linarith
lemma brk_le' (A B : Matrix n n ℂ) : opN (brk A B) ≤ 2 * (opN A * opN B) := by
  unfold brk; have a := opN_mul A B; have b := opN_mul B A
  have c := opN_add (A * B) (-(B * A)); rw [← sub_eq_add_neg] at c; have d := opN_neg (B * A); linarith [mul_comm (opN A) (opN B)]
lemma HDbrk (F : Matrix n n ℂ) {G : ℝ → Matrix n n ℂ} {G' : Matrix n n ℂ} {t : ℝ} (h : HD G G' t) : HD (fun t => brk F (G t)) (brk F G') t := fun i j => by
  have a := ((HD.const F t).mul h) i j; have b := (h.mul (HD.const F t)) i j
  have := a.sub b; unfold brk
  convert this using 1; simp
section fam
variable {ι : Type} [DecidableEq ι] (K : Finset ι) (s : ι → Matrix n n ℂ) {F : Matrix n n ℂ} {σ φ : ℝ}
/-- the general step -/
lemma lr_step (hS : Skew (∑ i ∈ K, s i)) {A : Matrix n n ℂ} {N : Finset ι} {d : ℕ} (hN : N.card ≤ d) (hc : ∀ j ∈ K, j ∉ N → brk (s j) A = 0) {a : ℝ} (hA : opN A ≤ a) (hσ : ∀ i ∈ K, opN (s i) ≤ σ)
    (σ0 : 0 ≤ σ) {M MA t : ℝ} (ht : 0 ≤ t) (M0 : 0 ≤ M) (MA0 : 0 ≤ MA) (h1 : ∀ i ∈ K, ∀ x, 0 ≤ x → x ≤ t → opN (brk F (cj (Et (∑ i ∈ K, s i) x) (s i))) ≤ M)
    (h2 : ∀ x, 0 ≤ x → x ≤ t → opN (brk F (cj (Et (∑ i ∈ K, s i) x) A)) ≤ MA) :
    opN (brk F (cj (Et (∑ i ∈ K, s i) t) A)) ≤ opN (brk F A) + d * (2 * (a * M) + 2 * (σ * MA)) * t := by
  set S := ∑ i ∈ K, s i with hSd
  have a0 : 0 ≤ a := (opN_nonneg _).trans hA
  have key := mvt (F := fun t => brk F (cj (Et S t) A)) (F' := fun t => brk F (cj (Et S t) (brk S A))) (fun t => HDbrk F (cj_der hS A t)) (c := d * (2 * (a * M) + 2 * (σ * MA))) (by positivity) ht (fun x x0 x1 => by
    have u := Et_unit hS x
    have e : brk F (cj (Et S x) (brk S A)) = ∑ j ∈ K.filter (· ∈ N), brk F (brk (cj (Et S x) (s j)) (cj (Et S x) A)) := by
      have e1 : brk S A = ∑ j ∈ K.filter (· ∈ N), brk (s j) A := by
        rw [Finset.sum_filter, hSd]; unfold brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        split_ifs with h
        · rfl
        · exact hc j hj h
      have e2 : ∀ (T : Finset ι) (X : ι → Matrix n n ℂ), brk F (∑ j ∈ T, X j) = ∑ j ∈ T, brk F (X j) := fun T X => by unfold brk; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [e1, cj_sum, e2]; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; unfold brk; rw [cj_sub, cj_mul u.2, cj_mul u.2]
    show opN (brk F (cj (Et S x) (brk S A))) ≤ _
    rw [e]; refine (opN_sum _ _).trans ?_
    have t1 : ∀ j ∈ K.filter (· ∈ N), opN (brk F (brk (cj (Et S x) (s j)) (cj (Et S x) A))) ≤ 2 * (a * M) + 2 * (σ * MA) := fun j hj => by
      have hj := Finset.mem_filter.mp hj
      set X := cj (Et S x) (s j); set Y := cj (Et S x) A
      have nX : opN X ≤ σ := (opN_unit u.1 u.2 _).trans (hσ j hj.1)
      have nY : opN Y ≤ a := (opN_unit u.1 u.2 _).trans hA
      have jac : brk F (brk X Y) = brk (brk F X) Y + brk X (brk F Y) := by unfold brk; noncomm_ring
      rw [jac]; refine (opN_add _ _).trans (add_le_add ((brk_le' _ _).trans ?_) ((brk_le' _ _).trans ?_))
      · have := mul_le_mul (h1 j hj.1 x x0 x1) nY (opN_nonneg _) M0; rw [mul_comm a M]; exact mul_le_mul_of_nonneg_left this two_pos.le
      · exact mul_le_mul_of_nonneg_left (mul_le_mul nX (h2 x x0 x1) (opN_nonneg _) σ0) two_pos.le
    refine (Finset.sum_le_sum t1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (K.filter (· ∈ N)).card ≤ d := (Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2).trans hN
    exact_mod_cast this)
  have z : cj (Et S 0) A = A := by unfold cj; rw [Et_zero hS, one_mul, conjTranspose_one, mul_one]
  simp only [z] at key
  have := opN_add (brk F (cj (Et S t) A) - brk F A) (brk F A); rw [sub_add_cancel] at this; linarith
variable (F) in
/-- the hypotheses on the family -/
structure Fam (d : ℕ) (σ φ T : ℝ) : Prop where
  sk : Skew (∑ i ∈ K, s i)
  σ0 : 0 ≤ σ
  φ0 : 0 ≤ φ
  T0 : 0 ≤ T
  le : ∀ i ∈ K, opN (s i) ≤ σ
  nb : ∀ i ∈ K, ∃ N : Finset ι, N.card ≤ d ∧ ∀ j ∈ K, j ∉ N → brk (s j) (s i) = 0
  br : ∀ i ∈ K, opN (brk F (s i)) ≤ φ
  sm : 8 * d * σ * T ≤ 1
variable {K s} {d : ℕ} {T : ℝ}
lemma lr_fam (h : Fam K s F d σ φ T) : ∀ i ∈ K, ∀ x, 0 ≤ x → x ≤ T → opN (brk F (cj (Et (∑ i ∈ K, s i) x) (s i))) ≤ 2 * φ := by
  have := boot' (ι := ι × ℝ) (fun p => opN (brk F (cj (Et (∑ i ∈ K, s i) p.2) (s p.1)))) (P := fun p => p.1 ∈ K ∧ 0 ≤ p.2 ∧ p.2 ≤ T) (M0 := 2 * (opN F * σ)) (φ := φ)
    (fun p hp => (brk_le' _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((opN_unit (Et_unit h.sk _).1 (Et_unit h.sk _).2 _).trans (h.le _ hp.1)) (opN_nonneg _)) two_pos.le))
    (by have := opN_nonneg F; have := h.σ0; positivity) h.φ0 (fun M M0 hM p hp => by
      obtain ⟨N, n1, n2⟩ := h.nb p.1 hp.1
      have st := lr_step K s (F := F) h.sk n1 n2 (h.le _ hp.1) h.le h.σ0 (M := M) (MA := M) hp.2.1 M0 M0 (fun i hi x x0 x1 => hM (i, x) ⟨hi, x0, x1.trans hp.2.2⟩) (fun x x0 x1 => hM (p.1, x) ⟨hp.1, x0, x1.trans hp.2.2⟩)
      have b := h.br _ hp.1
      have k : d * (2 * (σ * M) + 2 * (σ * M)) * p.2 ≤ M / 2 := by
        have a1 : d * (2 * (σ * M) + 2 * (σ * M)) * p.2 = (8 * d * σ * p.2) * (M / 2) := by ring
        have a2 : 8 * d * σ * p.2 ≤ 1 := (mul_le_mul_of_nonneg_left hp.2.2 (by have := h.σ0; positivity)).trans h.sm
        rw [a1]; exact mul_le_of_le_one_left (by positivity) a2
      show opN _ ≤ _; linarith)
  exact fun i hi x x0 x1 => this (i, x) ⟨hi, x0, x1⟩
/-- **locality** -/
theorem lr (h : Fam K s F d σ φ T) (T1 : T ≤ 1) {A : Matrix n n ℂ} {N : Finset ι} (hN : N.card ≤ d) (hc : ∀ j ∈ K, j ∉ N → brk (s j) A = 0) {a φ' : ℝ} (hA : opN A ≤ a) (hb : opN (brk F A) ≤ φ') :
    ∀ x, 0 ≤ x → x ≤ T → opN (brk F (cj (Et (∑ i ∈ K, s i) x) A)) ≤ 2 * (φ' + 4 * d * a * φ) := by
  have a0 : 0 ≤ a := (opN_nonneg _).trans hA
  have p0 : 0 ≤ φ' := (opN_nonneg _).trans hb
  have := h.φ0; have := h.σ0
  have := boot' (ι := ℝ × Unit) (fun x => opN (brk F (cj (Et (∑ i ∈ K, s i) x.1) A))) (P := fun x => 0 ≤ x.1 ∧ x.1 ≤ T) (M0 := 2 * (opN F * a)) (φ := φ' + 4 * d * a * φ)
      (fun p hp => (brk_le' _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((opN_unit (Et_unit h.sk _).1 (Et_unit h.sk _).2 _).trans hA) (opN_nonneg _)) two_pos.le))
      (by have := opN_nonneg F; positivity) (by positivity) (fun M M0 hM p hp => by
        have st := lr_step K s (F := F) h.sk hN hc hA h.le h.σ0 (M := 2 * φ) (MA := M) hp.1 (by positivity) M0 (fun i hi x x0 x1 => lr_fam h i hi x x0 (x1.trans hp.2)) (fun x x0 x1 => hM (x, ()) ⟨x0, x1.trans hp.2⟩)
        have k : d * (2 * (σ * M)) * p.1 ≤ M / 2 := by
          have a1 : d * (2 * (σ * M)) * p.1 = (8 * d * σ * p.1) * (M / 4) := by ring
          have a2 : 8 * d * σ * p.1 ≤ 1 := (mul_le_mul_of_nonneg_left hp.2 (by positivity)).trans h.sm
          rw [a1]; exact (mul_le_of_le_one_left (by positivity) a2).trans (by linarith)
        have k2 : d * (2 * (a * (2 * φ))) * p.1 ≤ 4 * d * a * φ := by
          have : d * (2 * (a * (2 * φ))) * p.1 = (4 * d * a * φ) * p.1 := by ring
          rw [this]; exact mul_le_of_le_one_right (by positivity) (hp.2.trans T1)
        show opN _ ≤ _; have e : d * (2 * (a * (2 * φ)) + 2 * (σ * M)) * p.1 = d * (2 * (a * (2 * φ))) * p.1 + d * (2 * (σ * M)) * p.1 := by ring
        linarith)
  exact fun x x0 x1 => this (x, ()) ⟨x0, x1⟩
end fam
/-- change of the generator -/
theorem duhG {S S' F : Matrix n n ℂ} (h : Skew S) (h' : Skew S') {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hb : ∀ x, 0 ≤ x → x ≤ t → opN (brk (S - S') (cj (Et S x) F)) ≤ c) :
    opN (cj (Et S t) F - cj (Et S' t) F) ≤ c * t := by
  let P : ℝ → Matrix n n ℂ := fun x => (Et S' x)ᴴ * cj (Et S x) F * Et S' x
  have hP : ∀ x, HD P ((Et S' x)ᴴ * brk (S - S') (cj (Et S x) F) * Et S' x) x := fun x => by
    have := ((Et_der h' x).2.mul (cj_der h F x)).mul (Et_der h' x).1
    convert this using 1
    have e : cj (Et S x) (brk S F) = brk S (cj (Et S x) F) := by
      have u := Et_unit h x
      have c0 : cj (Et S x) S = S := by
        have : S * Et S x = Et S x * S := (fcal_comm (Kh (h.rsmul x)) (fun t => Complex.exp (Complex.I * t)) (B := S) (by rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc])).symm
        unfold cj; rw [← this, mul_assoc, u.1, mul_one]
      unfold brk; rw [cj_sub, cj_mul u.2, cj_mul u.2, c0]
    rw [e]; unfold brk; noncomm_ring
  have u' := Et_unit h' t
  have cn : ∀ x (B : Matrix n n ℂ), opN ((Et S' x)ᴴ * B * Et S' x) ≤ opN B := fun x B => by
    have := opN_unit (U := (Et S' x)ᴴ) (by rw [conjTranspose_conjTranspose]; exact (Et_unit h' x).2) (by rw [conjTranspose_conjTranspose]; exact (Et_unit h' x).1) B
    unfold cj at this; rwa [conjTranspose_conjTranspose] at this
  have key := mvt hP hc ht fun x x0 x1 => (cn x _).trans (hb x x0 x1)
  have e : cj (Et S t) F - cj (Et S' t) F = cj (Et S' t) (P t - P 0) := by
    have p0 : P 0 = F := by show (Et S' 0)ᴴ * cj (Et S 0) F * Et S' 0 = F; unfold cj; rw [Et_zero h, Et_zero h']; simp
    rw [p0, cj_sub]; congr 1
    show _ = Et S' t * ((Et S' t)ᴴ * cj (Et S t) F * Et S' t) * (Et S' t)ᴴ
    calc _ = (Et S' t * (Et S' t)ᴴ) * cj (Et S t) F * (Et S' t * (Et S' t)ᴴ) := by rw [u'.1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [e]; exact (opN_unit u'.1 u'.2 _).trans key
end FH.HX.Pm
#print axioms FH.HX.Pm.lr
#print axioms FH.HX.Pm.duhG
