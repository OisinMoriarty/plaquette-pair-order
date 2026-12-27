/-
FH.HX_Q: the bracket calculus of Lemma H.4 in abstract form.  `Q 𝓜 κ k c T`: all brackets of `T` with at most `k` elements of `𝓜` have
norm at most `c κ^j`.  Constants are uniform over all instances.
-/
import FH.HX_Tay
import FH.HX_Int
import FH.HX_Fam
import FH.HX_Four

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section Gen
variable {n : Type} [Fintype n] [DecidableEq n]
/-- control of brackets -/
def Q (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) : ℕ → ℝ → Matrix n n ℂ → Prop
  | 0, c, T => opN T ≤ c
  | k+1, c, T => opN T ≤ c ∧ ∀ M ∈ 𝓜, Q 𝓜 κ k (c * κ) (brk M T)
variable {𝓜 : Set (Matrix n n ℂ)} {κ : ℝ} {T T' : Matrix n n ℂ}
lemma Q.op {k : ℕ} {c : ℝ} (h : Q 𝓜 κ k c T) : opN T ≤ c := by cases k; exacts [h, h.1]
lemma Q.nn {k : ℕ} {c : ℝ} (h : Q 𝓜 κ k c T) : 0 ≤ c := (opN_nonneg _).trans h.op
lemma Q.down : ∀ {k : ℕ} {c : ℝ} {T : Matrix n n ℂ}, Q 𝓜 κ (k+1) c T → Q 𝓜 κ k c T
  | 0, _, _, h => h.1
  | k+1, _, _, h => ⟨h.1, fun M hM => (h.2 M hM).down⟩
lemma Q.le {k k' : ℕ} {c : ℝ} (h : Q 𝓜 κ k' c T) (hk : k ≤ k') : Q 𝓜 κ k c T := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.down
lemma brk_add' (M A B : Matrix n n ℂ) : brk M (A + B) = brk M A + brk M B := by unfold brk; rw [mul_add, add_mul]; abel
lemma brk_smul' (M A : Matrix n n ℂ) (z : ℂ) : brk M (z • A) = z • brk M A := by unfold brk; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
lemma brk_mul' (M A B : Matrix n n ℂ) : brk M (A * B) = brk M A * B + A * brk M B := by unfold brk; noncomm_ring
lemma brk_mull (A B T : Matrix n n ℂ) : brk (A * B) T = A * brk B T + brk A T * B := by unfold brk; noncomm_ring
lemma brk_swap (A B : Matrix n n ℂ) : brk A B = (-1:ℂ) • brk B A := by unfold brk; rw [neg_one_smul]; abel
variable (hκ : 0 ≤ κ)
include hκ
lemma Q.mono : ∀ {k : ℕ} {c c' : ℝ} {T : Matrix n n ℂ}, Q 𝓜 κ k c T → c ≤ c' → Q 𝓜 κ k c' T
  | 0, _, _, _, h, hc => le_trans h hc
  | k+1, _, _, _, h, hc => ⟨h.1.trans hc, fun M hM => (h.2 M hM).mono (mul_le_mul_of_nonneg_right hc hκ)⟩
omit hκ in
lemma Q.add : ∀ {k : ℕ} {c c' : ℝ} {T T' : Matrix n n ℂ}, Q 𝓜 κ k c T → Q 𝓜 κ k c' T' → Q 𝓜 κ k (c + c') (T + T')
  | 0, _, _, _, _, h, h' => (opN_add _ _).trans (add_le_add h h')
  | k+1, _, _, _, _, h, h' => ⟨(opN_add _ _).trans (add_le_add h.1 h'.1), fun M hM => by rw [brk_add', add_mul]; exact (h.2 M hM).add (h'.2 M hM)⟩
omit hκ in
lemma Q.smul (z : ℂ) : ∀ {k : ℕ} {c : ℝ} {T : Matrix n n ℂ}, Q 𝓜 κ k c T → Q 𝓜 κ k (‖z‖ * c) (z • T)
  | 0, _, _, h => (opN_smul' _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  | k+1, _, _, h => ⟨(opN_smul' _ _).trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)), fun M hM => by rw [brk_smul', mul_assoc]; exact (h.2 M hM).smul z⟩
omit hκ in
lemma Q.zero : ∀ {k : ℕ}, Q 𝓜 κ k 0 (0 : Matrix n n ℂ)
  | 0 => (opN_zero').le
  | k+1 => ⟨(opN_zero').le, fun M hM => by rw [zero_mul, show brk M 0 = 0 by unfold brk; simp]; exact Q.zero⟩
omit hκ in
lemma Q.sum {ι : Type} {k : ℕ} (s : Finset ι) {c : ι → ℝ} {F : ι → Matrix n n ℂ} (h : ∀ i ∈ s, Q 𝓜 κ k (c i) (F i)) : Q 𝓜 κ k (∑ i ∈ s, c i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Q.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Q.mul : ∀ {k : ℕ} {c c' : ℝ} {T T' : Matrix n n ℂ}, Q 𝓜 κ k c T → Q 𝓜 κ k c' T' → Q 𝓜 κ k (2^k * (c * c')) (T * T')
  | 0, _, _, _, _, h, h' => by rw [pow_zero, one_mul]; exact (opN_mul _ _).trans (mul_le_mul h h' (opN_nonneg _) h.nn)
  | k+1, c, c', T, T', h, h' => by
    have cc : 0 ≤ c * c' := mul_nonneg h.nn h'.nn
    refine ⟨?_, fun M hM => ?_⟩
    · refine (opN_mul _ _).trans ((mul_le_mul h.1 h'.1 (opN_nonneg _) h.nn).trans ?_)
      exact le_mul_of_one_le_left cc (one_le_pow₀ (by norm_num))
    · rw [brk_mul']
      refine (((h.2 M hM).mul h'.down).add (h.down.mul (h'.2 M hM))).mono hκ (le_of_eq ?_)
      rw [pow_succ]; ring
omit hκ in
lemma Q.lim {ι : Type} {l : Filter ι} [l.NeBot] : ∀ {k : ℕ} {c : ℝ} {F : ι → Matrix n n ℂ} {T : Matrix n n ℂ}, (∀ i j, Tendsto (fun a => F a i j) l (𝓝 (T i j))) → (∀ a, Q 𝓜 κ k c (F a)) → Q 𝓜 κ k c T := by
  have base : ∀ {c : ℝ} {F : ι → Matrix n n ℂ} {T : Matrix n n ℂ}, (∀ i j, Tendsto (fun a => F a i j) l (𝓝 (T i j))) → (∀ a, opN (F a) ≤ c) → opN T ≤ c := by
    intro c F T h hc
    have c0 : 0 ≤ c := by obtain ⟨a⟩ := l.nonempty_of_neBot; exact (opN_nonneg _).trans (hc a)
    refine opN_form c0 fun v w => ?_
    have e : ∀ A : Matrix n n ℂ, (inner ℂ v (act A w) : ℂ) = ∑ i, ∑ j, A i j * (w j * conj (v i)) := fun A => by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [act_apply, RCLike.inner_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have t : Tendsto (fun a => (inner ℂ v (act (F a) w) : ℂ).re) l (𝓝 (inner ℂ v (act T w) : ℂ).re) := by
      refine (Complex.continuous_re.tendsto _).comp ?_
      simp only [e]; exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (h i j).mul_const _
    refine le_of_tendsto t (Eventually.of_forall fun a => ?_)
    calc _ ≤ ‖(inner ℂ v (act (F a) w) : ℂ)‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖act (F a) w‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (c * ‖w‖) := mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans (mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  intro k
  induction k with
  | zero => intro c F T h hc; exact base h hc
  | succ k ih =>
    intro c F T h hc
    refine ⟨base h fun a => (hc a).1, fun M hM => ih (F := fun a => brk M (F a)) (fun i j => ?_) fun a => (hc a).2 M hM⟩
    simp only [brk, Matrix.sub_apply, mul_apply]
    exact (tendsto_finset_sum _ fun x _ => (h x j).const_mul _).sub (tendsto_finset_sum _ fun x _ => (h i x).mul_const _)
omit hκ in
lemma HD.brk (M : Matrix n n ℂ) {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {t : ℝ} (h : HD F F' t) : HD (fun t => HI.brk M (F t)) (HI.brk M F') t := by
  have a := (HD.const M t).mul h; have b := h.mul (HD.const M t)
  intro i j; have := (a i j).sub (b i j)
  refine this.congr_deriv ?_
  unfold HI.brk; simp
omit hκ in
/-- mean value inequality -/
lemma Q.mvt : ∀ {k : ℕ} {c s : ℝ} {F F' : ℝ → Matrix n n ℂ}, (∀ t, HD F (F' t) t) → F 0 = 0 → (∀ t, |t| ≤ |s| → Q 𝓜 κ k c (F' t)) → Q 𝓜 κ k (|s| * c) (F s) := by
  have base : ∀ {c s : ℝ} {F F' : ℝ → Matrix n n ℂ}, (∀ t, HD F (F' t) t) → F 0 = 0 → (∀ t, |t| ≤ |s| → opN (F' t) ≤ c) → opN (F s) ≤ |s| * c := by
    intro c s F F' hd h0 hc
    have c0 : 0 ≤ c := (opN_nonneg _).trans (hc 0 (by simp))
    refine opN_form (by positivity) fun v w => ?_
    have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc 0 s) (f := fun t => (inner ℂ v (act (F t) w) : ℂ).re) (f' := fun t => (inner ℂ v (act (F' t) w) : ℂ).re) (C := c * (‖v‖ * ‖w‖))
      (fun t _ => (form_der (hd t) v w).hasDerivWithinAt) (fun t ht => by
        have ht' : |t| ≤ |s| := by have := Set.abs_sub_left_of_mem_uIcc ht; simpa using this
        rw [Real.norm_eq_abs]
        calc _ ≤ ‖(inner ℂ v (act (F' t) w) : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖v‖ * ‖act (F' t) w‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (c * ‖w‖) := mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans (mul_le_mul_of_nonneg_right (hc t ht') (norm_nonneg _))) (norm_nonneg _)
          _ = _ := by ring) (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [h0] at m
    have z : act (0 : Matrix n n ℂ) w = 0 := by have := act_smul (0:ℂ) (0 : Matrix n n ℂ) w; simpa using this
    rw [z, inner_zero_right, Complex.zero_re, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at m
    exact (le_abs_self _).trans (m.trans (le_of_eq (by ring)))
  intro k
  induction k with
  | zero => intro c s F F' hd h0 hc; exact base hd h0 hc
  | succ k ih =>
    intro c s F F' hd h0 hc
    refine ⟨base hd h0 fun t ht => (hc t ht).1, fun M hM => ?_⟩
    rw [mul_assoc]
    exact ih (F := fun t => HI.brk M (F t)) (F' := fun t => HI.brk M (F' t)) (fun t => (hd t).brk M) (by simp only [h0]; unfold HI.brk; simp) fun t ht => (hc t ht).2 M hM
end Gen

/-- one instance: normalised sums `𝓜`, `κ = 1/N`, `B` -/
structure Inst (n : Type) [Fintype n] [DecidableEq n] (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) (B : Matrix n n ℂ) : Prop where
  k0 : 0 ≤ κ
  le : ∀ M ∈ 𝓜, opN M ≤ 1
  br : ∀ M ∈ 𝓜, ∀ M' ∈ 𝓜, ∃ M'' ∈ 𝓜, brk M M' = ((2 * κ : ℝ):ℂ) • M''
  b : B ∈ 𝓜
  bs : Bᴴ ∈ 𝓜
section I
variable {n : Type} [Fintype n] [DecidableEq n] {𝓜 : Set (Matrix n n ℂ)} {κ : ℝ} {B : Matrix n n ℂ}
lemma Inst.m (I : Inst n 𝓜 κ B) : ∀ (k : ℕ) {M : Matrix n n ℂ}, M ∈ 𝓜 → Q 𝓜 κ k (2^k) M
  | 0, M, h => by rw [pow_zero]; exact I.le M h
  | k+1, M, h => ⟨(I.le M h).trans (one_le_pow₀ (by norm_num)), fun M' h' => by
      obtain ⟨M'', h2, e⟩ := I.br M' h' M h
      rw [e]; refine ((I.m k h2).smul _).mono I.k0 (le_of_eq ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (by have := I.k0; positivity), pow_succ]; ring⟩
/-- `iP` -/
def iP (B : Matrix n n ℂ) : Matrix n n ℂ := Complex.I • (Bᴴ * B)
lemma iP_sk : Skew (iP B) := by unfold Skew iP; rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]; simp
/-- `[iP, T]` gains `κ` -/
lemma Inst.brP (I : Inst n 𝓜 κ B) {k : ℕ} {c : ℝ} {T : Matrix n n ℂ} (h : Q 𝓜 κ (k+1) c T) : Q 𝓜 κ k (2 * 4^k * c * κ) (brk (iP B) T) := by
  have e : brk (iP B) T = Complex.I • (Bᴴ * brk B T + brk Bᴴ T * B) := by rw [← brk_mull]; unfold iP brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [e]
  refine (((((I.m k I.bs).mul I.k0 (h.2 B I.b)).add ((h.2 _ I.bs).mul I.k0 (I.m k I.b)))).smul Complex.I).mono I.k0 (le_of_eq ?_)
  rw [Complex.norm_I, show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; ring
lemma Inst.P (I : Inst n 𝓜 κ B) (k : ℕ) : Q 𝓜 κ k (2^k * (2^k * 2^k)) (iP B) := by
  have := ((I.m k I.bs).mul I.k0 (I.m k I.b)).smul Complex.I; rwa [Complex.norm_I, one_mul] at this
end I

/-- `e^{isP}` -/
theorem expQ (k : ℕ) : ∃ (C : ℝ) (p : ℕ), 1 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) (B : Matrix n n ℂ), Inst n 𝓜 κ B →
    ∀ s : ℝ, Q 𝓜 κ k (C * (1 + |s|)^p) (Et (iP B) s) := by
  have o1 : ∀ {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (s : ℝ), opN (Et (iP B) s) ≤ 1 := fun B s => by
    have u := Et_unit (iP_sk (B := B)) s
    have := opN_star_le (Et (iP B) s)ᴴ
    refine opN_le zero_le_one fun v => ?_
    have e : (inner ℂ (act (Et (iP B) s) v) (act (Et (iP B) s) v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, u.2, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e2 : ‖act (Et (iP B) s) v‖^2 = ‖v‖^2 := by exact_mod_cast e
    rw [one_mul]; exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2)
  induction k with
  | zero => exact ⟨1, 0, le_rfl, fun n _ _ 𝓜 κ B I s => by rw [pow_zero, mul_one]; exact o1 B s⟩
  | succ k ih =>
    obtain ⟨C, p, hC, h⟩ := ih
    set c : ℝ := 2 * 4^k * (2^(k+1)) with hc
    set A := 2^k * (2^k * (2^k * (C * c) * C) * C) with hA
    have c1 : 1 ≤ c := by rw [hc]; have a := one_le_pow₀ (n := k) (show (1:ℝ) ≤ 4 by norm_num); have b := one_le_pow₀ (n := k+1) (show (1:ℝ) ≤ 2 by norm_num); nlinarith
    have A0 : 0 ≤ A := by positivity
    refine ⟨1 + A, 3 * p + 1, by linarith, fun n _ _ 𝓜 κ B I s => ⟨?_, fun M hM => ?_⟩⟩
    · refine (o1 B s).trans ?_
      have : 1 ≤ (1 + |s|)^(3*p+1) := one_le_pow₀ (by linarith [abs_nonneg s])
      nlinarith
    · have sk := iP_sk (B := B)
      have u := Et_unit sk s
      set F : ℝ → Matrix n n ℂ := fun t => cj (Et (iP B) t) M - M with hF
      have hd : ∀ t, HD F (cj (Et (iP B) t) (brk (iP B) M)) t := fun t i j => by have := (cj_der sk M t i j).sub_const (M i j); exact this
      have F0 : F 0 = 0 := by simp only [hF]; rw [Et_zero sk]; unfold cj; simp
      have x1 : ∀ t, |t| ≤ |s| → C * (1 + |t|)^p ≤ C * (1 + |s|)^p := fun t ht => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) (by linarith)
      have q := Q.mvt (𝓜 := 𝓜) (κ := κ) (k := k) (s := s) (c := 2^k * (2^k * (C * (1 + |s|)^p * (c * κ)) * (C * (1 + |s|)^p))) (F' := fun t => cj (Et (iP B) t) (brk (iP B) M)) hd F0 fun t ht => by
        have a1 := (h n 𝓜 κ B I t).mono I.k0 (x1 t ht)
        have a2 := (h n 𝓜 κ B I (-t)).mono I.k0 (x1 (-t) (by rwa [abs_neg]))
        rw [← Et_star sk] at a2
        have a3 : Q 𝓜 κ k (c * κ) (brk (iP B) M) := (I.brP (I.m (k+1) hM)).mono I.k0 (le_of_eq (by rw [hc]))
        unfold cj; exact (a1.mul I.k0 a3).mul I.k0 a2
      have e : brk M (Et (iP B) s) = (-1:ℂ) • (F s * Et (iP B) s) := by
        simp only [hF]; unfold cj brk; rw [sub_mul, mul_assoc _ (Et (iP B) s)ᴴ, u.2, mul_one, neg_one_smul]; abel
      rw [e]
      refine ((q.mul I.k0 (h n 𝓜 κ B I s)).smul _).mono I.k0 ?_
      rw [norm_neg, norm_one, one_mul]
      have s0 : 0 ≤ |s| := abs_nonneg s
      calc _ = A * (|s| * (1+|s|)^(3*p)) * κ := by rw [hA, mul_comm 3 p, pow_mul]; ring
        _ ≤ A * ((1 + |s|)^(3*p+1)) * κ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ A0) I.k0
            rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) I.k0
/-- outer bracket with `e^{isP}` -/
theorem expB (k : ℕ) : ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) (B : Matrix n n ℂ), Inst n 𝓜 κ B →
    ∀ (s c : ℝ) (T : Matrix n n ℂ), Q 𝓜 κ (k+1) c T → Q 𝓜 κ k (C * (1 + |s|)^p * (c * κ)) (brk (Et (iP B) s) T) := by
  obtain ⟨C, p, hC, h⟩ := expQ k
  set A := 2^k * (2^k * (2^k * (C * (2 * 4^k)) * C) * C) with hA
  have A0 : 0 ≤ A := by positivity
  refine ⟨A, 3 * p + 1, A0, fun n _ _ 𝓜 κ B I s c T hT => ?_⟩
  have sk := iP_sk (B := B)
  have u := Et_unit sk s
  have c0 := hT.nn
  have k0 := I.k0
  set F : ℝ → Matrix n n ℂ := fun t => cj (Et (iP B) t) T - T with hF
  have hd : ∀ t, HD F (cj (Et (iP B) t) (brk (iP B) T)) t := fun t i j => by have := (cj_der sk T t i j).sub_const (T i j); exact this
  have F0 : F 0 = 0 := by simp only [hF]; rw [Et_zero sk]; unfold cj; simp
  have x1 : ∀ t, |t| ≤ |s| → C * (1 + |t|)^p ≤ C * (1 + |s|)^p := fun t ht => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) (by linarith)
  have q := Q.mvt (𝓜 := 𝓜) (κ := κ) (k := k) (s := s) (c := 2^k * (2^k * (C * (1 + |s|)^p * (2 * 4^k * c * κ)) * (C * (1 + |s|)^p))) (F' := fun t => cj (Et (iP B) t) (brk (iP B) T)) hd F0 fun t ht => by
    have a1 := (h n 𝓜 κ B I t).mono I.k0 (x1 t ht)
    have a2 := (h n 𝓜 κ B I (-t)).mono I.k0 (x1 (-t) (by rwa [abs_neg]))
    rw [← Et_star sk] at a2
    unfold cj; exact (a1.mul I.k0 (I.brP hT)).mul I.k0 a2
  have e : brk (Et (iP B) s) T = F s * Et (iP B) s := by
    simp only [hF]; unfold cj brk; rw [sub_mul, mul_assoc _ (Et (iP B) s)ᴴ, u.2, mul_one]
  rw [e]
  refine (q.mul I.k0 (h n 𝓜 κ B I s)).mono I.k0 ?_
  have s0 : 0 ≤ |s| := abs_nonneg s
  calc _ = A * (|s| * (1+|s|)^(3*p)) * (c * κ) := by rw [hA, mul_comm 3 p, pow_mul]; ring
    _ ≤ A * ((1 + |s|)^(3*p+1)) * (c * κ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ A0) (mul_nonneg c0 I.k0)
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

section Fn
variable {n : Type} [Fintype n] [DecidableEq n]
lemma P_he (B : Matrix n n ℂ) : Herm (Bᴴ * B) := by unfold Herm; rw [conjTranspose_mul, conjTranspose_conjTranspose]
/-- eigenvalues of `B†B` are in `[0,1]` -/
lemma P_spec {B : Matrix n n ℂ} (h : opN B ≤ 1) (i : n) : 0 ≤ eE _ (P_he B) i ∧ eE _ (P_he B) i ≤ 1 := by
  have r := rot_H (P_he B)
  have e : ((eE _ (P_he B) i : ℝ):ℂ) = ((∑ k, ‖(B * eU _ (P_he B)) k i‖^2 : ℝ):ℂ) := by
    have := congrFun (congrFun r i) i; rw [diagonal_apply_eq] at this; rw [← this]; unfold rot
    rw [show (eU (Bᴴ * B) (P_he B))ᴴ * (Bᴴ * B) * eU (Bᴴ * B) (P_he B) = (B * eU (Bᴴ * B) (P_he B))ᴴ * (B * eU (Bᴴ * B) (P_he B)) by rw [conjTranspose_mul]; simp only [mul_assoc]]
    rw [mul_apply]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have e' : eE _ (P_he B) i = ∑ k, ‖(B * eU _ (P_he B)) k i‖^2 := by exact_mod_cast e
  refine ⟨by rw [e']; positivity, ?_⟩
  rw [e']
  have a := norm_act_le (B * eU _ (P_he B)) (EuclideanSpace.single i (1:ℂ))
  have b : ‖act (B * eU _ (P_he B)) (EuclideanSpace.single i (1:ℂ))‖^2 = ∑ k, ‖(B * eU _ (P_he B)) k i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_apply]; simp
  rw [← b]
  have c : opN (B * eU _ (P_he B)) ≤ 1 := by
    have u : opN (eU _ (P_he B)) ≤ 1 := by
      refine opN_le zero_le_one fun v => ?_
      have e : (inner ℂ (act (eU _ (P_he B)) v) (act (eU _ (P_he B)) v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, eU_mul', act_one]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
      have e2 : ‖act (eU _ (P_he B)) v‖^2 = ‖v‖^2 := by exact_mod_cast e
      rw [one_mul]; exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2)
    exact (opN_mul _ _).trans (mul_le_one₀ h (opN_nonneg _) u)
  have : ‖act (B * eU _ (P_he B)) (EuclideanSpace.single i (1:ℂ))‖ ≤ 1 := a.trans (by simpa using c)
  exact pow_le_one₀ (norm_nonneg _) this
lemma fcal_ext {A : Matrix n n ℂ} (hA : Herm A) {f g : ℝ → ℂ} (h : ∀ i, f (eE A hA i) = g (eE A hA i)) : fcal A f = fcal A g := by
  rw [fcal_def hA, fcal_def hA]; congr 2; congr 1; funext i; exact h i
lemma Et_fcal (B : Matrix n n ℂ) (s : ℝ) : Et (iP B) s = fcal (Bᴴ * B) fun x => Complex.exp (Complex.I * ((s * x : ℝ):ℂ)) := by
  have e : -Complex.I • iP B = Bᴴ * B := by unfold iP; rw [smul_smul]; simp
  have h := fcal_scale (P_he B) s fun x => Complex.exp (Complex.I * x)
  unfold Et uexp; rw [show -Complex.I • ((s:ℂ) • iP B) = (s:ℂ) • (Bᴴ * B) by rw [smul_comm, e], h, fcal_def (P_he B)]
/-- `g(P)` as a trigonometric series, entrywise -/
lemma fn_tend {B : Matrix n n ℂ} (hB : opN B ≤ 1) {g : ℝ → ℝ} {c : ℤ → ℂ} (h : ∀ x, 0 ≤ x → x ≤ 1 → HasSum (fun n : ℤ => c n * Complex.exp (Complex.I * ((n * x : ℝ) : ℂ))) (g x : ℂ)) (i j : n) :
    Tendsto (fun s : Finset ℤ => (∑ m ∈ s, c m • Et (iP B) m) i j) atTop (𝓝 (fcal (Bᴴ * B) (fun t => (g t : ℂ)) i j)) := by
  set U := eU _ (P_he B) with hU; set l := eE _ (P_he B) with hl
  have ent : ∀ f : ℝ → ℂ, fcal (Bᴴ * B) f i j = ∑ k, U i k * f (l k) * Uᴴ k j := fun f => by
    rw [fcal_def (P_he B), mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal]
  have e : ∀ s : Finset ℤ, (∑ m ∈ s, c m • Et (iP B) m) i j = ∑ k, U i k * (∑ m ∈ s, c m * Complex.exp (Complex.I * ((m * l k : ℝ) : ℂ))) * Uᴴ k j := fun s => by
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Et_fcal, ent, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [e, ent]
  exact tendsto_finset_sum _ fun k _ => (((h (l k) (P_spec hB k).1 (P_spec hB k).2)).const_mul (U i k)).mul_const _
end Fn

/-- **functions of `P`**: size and outer bracket -/
theorem fnQ {g : ℝ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (𝓜 : Set (Matrix n n ℂ)) (κ : ℝ) (B : Matrix n n ℂ), Inst n 𝓜 κ B →
    Q 𝓜 κ k C (fcal (Bᴴ * B) fun t => (g t : ℂ)) ∧ ∀ (c : ℝ) (T : Matrix n n ℂ), Q 𝓜 κ (k+1) c T → Q 𝓜 κ k (C * (c * κ)) (brk (fcal (Bᴴ * B) fun t => (g t : ℂ)) T) := by
  obtain ⟨C1, p1, h1, H1⟩ := expQ k
  obtain ⟨C2, p2, h2, H2⟩ := expB k
  obtain ⟨c, sc, hc⟩ := four_rep hg (max p1 p2)
  set S := ∑' n : ℤ, ‖c n‖ * (1 + |(n:ℝ)|)^(max p1 p2)
  have t0 : ∀ n : ℤ, 0 ≤ ‖c n‖ * (1 + |(n:ℝ)|)^(max p1 p2) := fun n => by positivity
  have S0 : 0 ≤ S := tsum_nonneg t0
  have fin : ∀ (s : Finset ℤ) (D : ℝ) (p : ℕ), 0 ≤ D → p ≤ max p1 p2 → ∑ m ∈ s, ‖c m‖ * (D * (1 + |(m:ℝ)|)^p) ≤ D * S := fun s D p hD hp => by
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (le_trans (le_of_eq (Finset.mul_sum s (fun n : ℤ => ‖c n‖ * (1 + |(n:ℝ)|)^(max p1 p2)) D).symm) (mul_le_mul_of_nonneg_left (sc.sum_le_tsum s fun n _ => t0 n) hD))
    calc _ = D * (‖c m‖ * (1 + |(m:ℝ)|)^p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg (m:ℝ)]) hp) (norm_nonneg _)) hD
  refine ⟨(C1 + C2) * S, by positivity, fun n _ _ 𝓜 κ B I => ⟨?_, fun a T hT => ?_⟩⟩
  · refine (Q.lim (fn_tend (I.le B I.b) hc) fun s => ((Q.sum s fun m _ => (H1 n 𝓜 κ B I m).smul (c m)).mono I.k0 (fin s C1 p1 (by linarith) (le_max_left _ _)))).mono I.k0 ?_
    nlinarith
  · have ak : 0 ≤ a * κ := mul_nonneg hT.nn I.k0
    have t : ∀ i j, Tendsto (fun s : Finset ℤ => (brk (∑ m ∈ s, c m • Et (iP B) m) T) i j) atTop (𝓝 ((brk (fcal (Bᴴ * B) fun t => (g t : ℂ)) T) i j)) := fun i j => by
      simp only [brk, Matrix.sub_apply, mul_apply]
      exact (tendsto_finset_sum _ fun x _ => (fn_tend (I.le B I.b) hc i x).mul_const _).sub (tendsto_finset_sum _ fun x _ => (fn_tend (I.le B I.b) hc x j).const_mul _)
    refine (Q.lim (k := k) (c := C2 * S * (a * κ)) t fun s => ?_).mono I.k0 (mul_le_mul_of_nonneg_right (by nlinarith) ak)
    have e : brk (∑ m ∈ s, c m • Et (iP B) m) T = ∑ m ∈ s, c m • brk (Et (iP B) m) T := by
      unfold brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [e]
    refine (Q.sum s fun m _ => (H2 n 𝓜 κ B I m a T hT).smul (c m)).mono I.k0 ?_
    calc _ = (∑ m ∈ s, ‖c m‖ * (C2 * (1 + |(m:ℝ)|)^p2)) * (a * κ) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (fin s C2 p2 h2 (le_max_right _ _)) ak
#print axioms fnQ
end FH.HX
