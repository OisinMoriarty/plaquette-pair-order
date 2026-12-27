/-
FH.HR_Brk (second encoding of Parts H, I): Step 3 of Lemma I.5 (line 1897), `⟨χ,[b_p,[K,b_p†]]χ⟩ ≤ C/N`, proved from the corrected
Lemma I.1 (`I_1'` of FH/HR_Refute.lean) and the bound (I4) for the failure density.  The constant is `32 + 2|μ| + 4C₁ε + 4C₁q̄/ε`.
-/
import FH.HR_Refute
import FH.HR_Char

open Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

section Op
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma opN_le {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, ‖act A v‖ ≤ c * ‖v‖) : opN A ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h
lemma opN_mul (A B : Matrix n n ℂ) : opN (A * B) ≤ opN A * opN B := by
  refine opN_le (mul_nonneg (opN_nonneg _) (opN_nonneg _)) fun v => ?_
  rw [act_mul]
  calc _ ≤ opN A * ‖act B v‖ := norm_act_le _ _
    _ ≤ opN A * (opN B * ‖v‖) := mul_le_mul_of_nonneg_left (norm_act_le _ _) (opN_nonneg _)
    _ = _ := by ring
lemma opN_add (A B : Matrix n n ℂ) : opN (A + B) ≤ opN A + opN B := by
  refine opN_le (add_nonneg (opN_nonneg _) (opN_nonneg _)) fun v => ?_
  rw [act_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (norm_act_le _ _) (norm_act_le _ _))
lemma opN_sub (A B : Matrix n n ℂ) : opN (A - B) ≤ opN A + opN B := by
  refine opN_le (add_nonneg (opN_nonneg _) (opN_nonneg _)) fun v => ?_
  rw [act_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (norm_act_le _ _) (norm_act_le _ _))
lemma opN_star_le (A : Matrix n n ℂ) : opN Aᴴ ≤ opN A := by
  refine opN_le (opN_nonneg _) fun v => ?_
  by_cases h0 : ‖act Aᴴ v‖ = 0
  · rw [h0]; exact mul_nonneg (opN_nonneg _) (norm_nonneg _)
  have h1 : ‖act Aᴴ v‖ * ‖act Aᴴ v‖ ≤ ‖v‖ * (opN A * ‖act Aᴴ v‖) := by
    have e : ((‖act Aᴴ v‖ * ‖act Aᴴ v‖ : ℝ) : ℂ) = inner ℂ v (act A (act Aᴴ v)) := by
      rw [← inner_act, inner_self_eq_norm_sq_to_K, pow_two]; push_cast; rfl
    have e2 : ‖(inner ℂ v (act A (act Aᴴ v)) : ℂ)‖ = ‖act Aᴴ v‖ * ‖act Aᴴ v‖ := by
      rw [← e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← e2]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_act_le _ _) (norm_nonneg _))
  have h2 : 0 < ‖act Aᴴ v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  nlinarith
/-- an orthogonal projection is a contraction, and `‖Pv‖² = ⟨v,Pv⟩` -/
lemma proj_sq {P : Matrix n n ℂ} (h1 : Pᴴ = P) (h2 : P * P = P) (v : Vec n) : ‖act P v‖^2 = (ev v P).re := by
  have e : ((‖act P v‖^2 : ℝ) : ℂ) = ev v P := by
    unfold ev; rw [show act P v = act P (act P v) by rw [← act_mul, h2]] 
    conv_rhs => rw [← inner_act, h1]
    rw [← act_mul, h2, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← e, Complex.ofReal_re]
lemma proj_le {P : Matrix n n ℂ} (h1 : Pᴴ = P) (h2 : P * P = P) (v : Vec n) : ‖act P v‖ ≤ ‖v‖ := by
  have h := proj_sq h1 h2 v
  have h3 : (ev v P).re ≤ ‖v‖ * ‖act P v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_contra hc; push_neg at hc
  nlinarith [norm_nonneg v]
lemma brk_opN (A B : Matrix n n ℂ) : opN (brk A B) ≤ 2 * (opN A * opN B) := by
  unfold brk; refine (opN_sub _ _).trans ?_
  have := opN_mul A B; have := opN_mul B A; linarith [mul_comm (opN A) (opN B)]
end Op

/-! ## local algebra -/
section Loc
variable {D : Local} (hD : D.Good)
lemma nrm1 {v : Loc → ℝ} (h : ‖lift1 v‖ = 1) : ∑ s, v s * v s = 1 := by
  have h2 : ‖lift1 v‖^2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  rw [← h2, ← Equiv.sum_comp (Equiv.funUnique Unit Loc)]
  refine Finset.sum_congr rfl fun s _ => ?_
  show _ = ‖((v (s ()) : ℝ) : ℂ)‖^2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]; rfl
lemma kb_mul (a b c d : Loc → ℝ) : kb a b * kb c d = ((∑ s, b s * c s : ℝ) : ℂ) • kb a d := by
  ext s s'; rw [mul_apply, Matrix.smul_apply]; unfold kb; push_cast; rw [smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring
lemma kb_star (a b : Loc → ℝ) : (kb a b)ᴴ = kb b a := by ext s s'; simp [kb, conjTranspose_apply, mul_comm]
include hD
lemma k22 (a d : Loc → ℝ) : kb a D.v2 * kb D.v2 d = kb a d := by rw [kb_mul, nrm1 hD.unit2]; simp
lemma k44 (a d : Loc → ℝ) : kb a D.v4 * kb D.v4 d = kb a d := by rw [kb_mul, nrm1 hD.unit4]; simp
lemma k24 (a d : Loc → ℝ) : kb a D.v2 * kb D.v4 d = 0 := by rw [kb_mul, hD.orth]; simp
lemma k42 (a d : Loc → ℝ) : kb a D.v4 * kb D.v2 d = 0 := by
  rw [kb_mul, show ∑ s, D.v4 s * D.v2 s = 0 by rw [← hD.orth]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]; simp
lemma ploc_sq : (kb D.v2 D.v2 + kb D.v4 D.v4) * (kb D.v2 D.v2 + kb D.v4 D.v4) = kb D.v2 D.v2 + kb D.v4 D.v4 := by
  rw [add_mul, mul_add, mul_add, k22 hD, k44 hD, k24 hD, k42 hD]; simp
variable {S : Type} [Fintype S] [DecidableEq S]
lemma p_b (x : S) : D.pS x * D.bF x = (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.pS Local.bF; rw [emb_mul, add_mul, k22 hD, k42 hD, add_zero]
lemma b_p (x : S) : D.bF x * D.pS x = (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.pS Local.bF; rw [emb_mul, mul_add, k44 hD, k42 hD, zero_add]
lemma pS_sq (x : S) : D.pS x * D.pS x = (D.pS x : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.pS; rw [emb_mul, ploc_sq hD]
omit hD in
lemma pS_star (x : S) : (D.pS x)ᴴ = (D.pS x : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.pS; rw [emb_star, conjTranspose_add, kb_star, kb_star]
lemma q_b (x : S) : D.qF x * D.bF x = (0 : Matrix (S → Loc) (S → Loc) ℂ) := by unfold Local.qF; rw [sub_mul, one_mul, p_b hD, sub_self]
lemma b_q (x : S) : D.bF x * D.qF x = (0 : Matrix (S → Loc) (S → Loc) ℂ) := by unfold Local.qF; rw [mul_sub, mul_one, b_p hD, sub_self]
omit hD in
lemma qF_star (x : S) : (D.qF x)ᴴ = (D.qF x : Matrix (S → Loc) (S → Loc) ℂ) := by unfold Local.qF; rw [conjTranspose_sub, conjTranspose_one, pS_star]
lemma qF_sq (x : S) : D.qF x * D.qF x = (D.qF x : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.qF; rw [sub_mul, mul_sub, mul_sub, pS_sq hD]; simp
lemma bF_opN (x : S) : opN (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) ≤ 1 := by
  refine opN_le zero_le_one fun v => ?_
  set P : Matrix (S → Loc) (S → Loc) ℂ := emb x (kb D.v4 D.v4) with hP
  have h1 : Pᴴ = P := by rw [hP, emb_star, kb_star]
  have h2 : P * P = P := by rw [hP, emb_mul, k44 hD]
  have h3 : (D.bF x)ᴴ * D.bF x = P := by unfold Local.bF; rw [emb_star, kb_star, emb_mul, k22 hD]
  have h4 : ‖act (D.bF x) v‖^2 = (ev v P).re := by
    have : ((‖act (D.bF x) v‖^2 : ℝ) : ℂ) = ev v P := by
      unfold ev; rw [← h3, act_mul, ← inner_act_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← this, Complex.ofReal_re]
  rw [← proj_sq h1 h2] at h4
  have h5 := proj_le h1 h2 v
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h4]; exact pow_le_pow_left₀ (norm_nonneg _) h5 2)
/-- `b_x` commutes with `P_X`, `Q_X` -/
lemma b_P (x y : S) : D.bF x * D.pS y = D.pS y * (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := by
  by_cases h : x = y
  · subst h; rw [b_p hD, p_b hD]
  · exact emb_comm h _ _
lemma PX_ins {x : S} {X : Finset S} (hx : x ∉ X) : (D.PX (insert x X) : Matrix (S → Loc) (S → Loc) ℂ) = D.pS x * D.PX X := by
  unfold Local.PX Local.pS emb; rw [prodEmb_mul]; congr 1; funext y
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hy]
omit hD in
lemma PX_emp : (D.PX ∅ : Matrix (S → Loc) (S → Loc) ℂ) = 1 := by unfold Local.PX; simp [prodEmb_one]
lemma b_PX (x : S) (X : Finset S) : D.bF x * D.PX X = D.PX X * (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := by
  induction X using Finset.induction_on with
  | empty => rw [PX_emp, mul_one, one_mul]
  | insert y X hy ih => rw [PX_ins hD hy, ← mul_assoc, b_P hD, mul_assoc, ih, mul_assoc]
lemma PX_sq (X : Finset S) : D.PX X * D.PX X = (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.PX; rw [prodEmb_mul]; congr 1; funext y; split_ifs
  · exact ploc_sq hD
  · rw [mul_one]
lemma b_QX (x : S) (X : Finset S) : D.bF x * D.QX X = D.QX X * (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.QX; rw [mul_sub, sub_mul, b_PX hD, mul_one, one_mul]
lemma QX_sq (X : Finset S) : D.QX X * D.QX X = (D.QX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Local.QX; rw [sub_mul, mul_sub, mul_sub, PX_sq hD]; simp
/-- `⟨Q_X⟩ ≤ ∑_{x∈X}⟨q_x⟩` -/
lemma QX_le (X : Finset S) (v : Vec (S → Loc)) : ‖act (D.QX X) v‖^2 ≤ ∑ x ∈ X, (ev v (D.qF x)).re := by
  induction X using Finset.induction_on with
  | empty => unfold Local.QX; rw [PX_emp, sub_self]; have : act (0 : Matrix (S → Loc) (S → Loc) ℂ) v = 0 := by ext i; simp [act_apply]
             rw [this]; simp
  | insert x X hx ih =>
    rw [Finset.sum_insert hx]
    have e1 : (D.QX (insert x X) : Matrix (S → Loc) (S → Loc) ℂ) = D.QX X + D.PX X * D.qF x := by
      have c : D.pS x * D.PX X = D.PX X * (D.pS x : Matrix (S → Loc) (S → Loc) ℂ) := by
        rw [← PX_ins hD hx]; unfold Local.PX Local.pS emb; rw [prodEmb_mul]; congr 1; funext y
        by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hy]
      unfold Local.QX Local.qF; rw [PX_ins hD hx, mul_sub, mul_one, c]; abel
    have hq0 : D.QX X * D.PX X = (0 : Matrix (S → Loc) (S → Loc) ℂ) := by unfold Local.QX; rw [sub_mul, one_mul, PX_sq hD, sub_self]
    have hor : (inner ℂ (act (D.QX X) v) (act (D.PX X * D.qF x) v) : ℂ) = 0 := by
      rw [inner_act_left, ← act_mul, show (D.QX X)ᴴ = D.QX X from QX_herm D X, ← mul_assoc, hq0, zero_mul]
      have : act (0 : Matrix (S → Loc) (S → Loc) ℂ) v = 0 := by ext i; simp [act_apply]
      rw [this, inner_zero_right]
    have py : ‖act (D.QX (insert x X)) v‖^2 = ‖act (D.QX X) v‖^2 + ‖act (D.PX X * D.qF x) v‖^2 := by
      rw [e1, act_add, norm_add_sq (𝕜 := ℂ), hor]; simp
    have h2 : ‖act (D.PX X * D.qF x) v‖^2 ≤ (ev v (D.qF x)).re := by
      rw [act_mul, ← proj_sq (qF_star x) (qF_sq hD x)]
      exact pow_le_pow_left₀ (norm_nonneg _) (proj_le (PX_herm D X) (PX_sq hD X) _) 2
    rw [py]; linarith
end Loc

/-! ## the double bracket with one letter -/
section Let
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- `K ↦ ⟨χ,[B,[K,B†]]χ⟩` -/
def Lf (χ : Vec n) (B K : Matrix n n ℂ) : ℂ := ev χ (brk B (brk K Bᴴ))
lemma ev_add (χ : Vec n) (A B : Matrix n n ℂ) : ev χ (A + B) = ev χ A + ev χ B := by unfold ev; rw [act_add, inner_add_right]
lemma ev_smul (χ : Vec n) (c : ℂ) (A : Matrix n n ℂ) : ev χ (c • A) = c * ev χ A := by unfold ev; rw [act_smul, inner_smul_right]
lemma ev_sum {ι : Type*} (χ : Vec n) (s : Finset ι) (A : ι → Matrix n n ℂ) : ev χ (∑ i ∈ s, A i) = ∑ i ∈ s, ev χ (A i) := by
  unfold ev; rw [act_sum, inner_sum]
lemma Lf_add (χ : Vec n) (B K K' : Matrix n n ℂ) : Lf χ B (K + K') = Lf χ B K + Lf χ B K' := by
  unfold Lf; rw [← ev_add]; congr 1; unfold brk; noncomm_ring
lemma Lf_smul (χ : Vec n) (B : Matrix n n ℂ) (c : ℂ) (K : Matrix n n ℂ) : Lf χ B (c • K) = c * Lf χ B K := by
  unfold Lf; rw [← ev_smul]; congr 1; unfold brk
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, mul_sub, sub_mul]
lemma Lf_zero (χ : Vec n) (B : Matrix n n ℂ) : Lf χ B 0 = 0 := by have := Lf_smul χ B 0 0; rwa [zero_smul, zero_mul] at this
lemma Lf_sum {ι : Type*} (χ : Vec n) (B : Matrix n n ℂ) (s : Finset ι) (K : ι → Matrix n n ℂ) : Lf χ B (∑ i ∈ s, K i) = ∑ i ∈ s, Lf χ B (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Lf_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Lf_add, ih]
lemma Lf_comm {χ : Vec n} {B K : Matrix n n ℂ} (h : K * Bᴴ = Bᴴ * K) : Lf χ B K = 0 := by
  unfold Lf brk; rw [h, sub_self, mul_zero, zero_mul, sub_zero]; unfold ev
  have : act (0 : Matrix n n ℂ) χ = 0 := by ext i; simp [act_apply]
  rw [this, inner_zero_right]
lemma ev_QTQ {χ : Vec n} {Q T : Matrix n n ℂ} (h : Qᴴ = Q) (hT : T = Q * T * Q) : ‖ev χ T‖ ≤ opN T * ‖act Q χ‖^2 := by
  have : ev χ T = inner ℂ (act Q χ) (act T (act Q χ)) := by
    unfold ev; rw [inner_act_left, h, ← act_mul, ← act_mul]
    conv_lhs => rw [hT]
    
  rw [this]
  calc _ ≤ ‖act Q χ‖ * ‖act T (act Q χ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖act Q χ‖ * (opN T * ‖act Q χ‖) := mul_le_mul_of_nonneg_left (norm_act_le _ _) (norm_nonneg _)
    _ = _ := by ring
end Let
section Letter
variable {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {b : Site L → Matrix n n ℂ}
/-- one letter `A` on `X`, sandwiched by the projection `Q` -/
theorem letter (hb1 : ∀ x, opN (b x) ≤ 1) (hbb : ∀ x y, x ≠ y → b x * (b y)ᴴ = (b y)ᴴ * b x) {A Q : Matrix n n ℂ} {X : Finset (Site L)}
    (hA : ∀ y ∉ X, A * b y = b y * A ∧ A * (b y)ᴴ = (b y)ᴴ * A) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hbQ : ∀ x, b x * Q = Q * b x)
    (hAQ : A = Q * A * Q) (χ : Vec n) (p : Site L) :
    ‖Lf χ (bp b p) A‖ ≤ 4 * (X.card:ℝ)^2 * opN A * ((Nn L)⁻¹)^2 * ‖act Q χ‖^2 := by
  have hN := Nn_pos (L := L)
  have hbQ' : ∀ x, (b x)ᴴ * Q = Q * (b x)ᴴ := by
    intro x; have := congrArg conjTranspose (hbQ x); rw [conjTranspose_mul, conjTranspose_mul, hQ] at this; exact this.symm
  let c : Site L → ℂ := fun x => ((Nn L)⁻¹ : ℂ) * conj (chi p x)
  have hc : ∀ x, ‖c x‖ = (Nn L)⁻¹ := by
    intro x
    have h1 : ‖chi p x‖ = 1 := by
      have := chi_unit p x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
      have h2 : ‖chi p x‖^2 = 1 := by exact_mod_cast this
      nlinarith [norm_nonneg (chi p x)]
    show ‖((Nn L)⁻¹ : ℂ) * conj (chi p x)‖ = _
    rw [norm_mul, RCLike.norm_conj, h1, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have hbp : bp b p = ∑ x, c x • b x := by unfold bp; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  have ex1 : brk A (bp b p)ᴴ = ∑ y ∈ X, conj (c y) • brk A (b y)ᴴ := by
    rw [hbp, conjTranspose_sum]; unfold brk; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]; rfl
    · intro y _ hy; rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc, (hA y hy).2, sub_self]
  have ex2 : brk (bp b p) (brk A (bp b p)ᴴ) = ∑ x ∈ X, ∑ y ∈ X, (c x * conj (c y)) • brk (b x) (brk A (b y)ᴴ) := by
    rw [ex1, hbp]
    have h1 : ∀ T : Matrix n n ℂ, brk (∑ x, c x • b x) T = ∑ x, c x • brk (b x) T := by
      intro T; unfold brk; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h2 : ∀ x, brk (b x) (∑ y ∈ X, conj (c y) • brk A (b y)ᴴ) = ∑ y ∈ X, conj (c y) • brk (b x) (brk A (b y)ᴴ) := by
      intro x; unfold brk; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [h1, ← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [h2, Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ => smul_smul _ _ _
    · intro x _ hx
      rw [h2, Finset.sum_eq_zero, smul_zero]
      intro y hy
      have hxy : x ≠ y := fun e => hx (e ▸ hy)
      have a1 := (hA x hx).1; have a2 := hbb x y hxy
      have : brk (b x) (brk A (b y)ᴴ) = 0 := by
        unfold brk; rw [mul_sub, sub_mul]
        have e1 : b x * (A * (b y)ᴴ) = A * (b y)ᴴ * b x := by rw [← mul_assoc, ← a1, mul_assoc, a2, mul_assoc]
        have e2 : b x * ((b y)ᴴ * A) = (b y)ᴴ * A * b x := by rw [← mul_assoc, a2, mul_assoc, ← a1, mul_assoc]
        rw [e1, e2, sub_self]
      rw [this, smul_zero]
  have hterm : ∀ x y, ‖ev χ (brk (b x) (brk A (b y)ᴴ))‖ ≤ 4 * opN A * ‖act Q χ‖^2 := by
    intro x y
    have hS : brk (b x) (brk A (b y)ᴴ) = Q * brk (b x) (brk A (b y)ᴴ) * Q := by
      have s1 : ∀ F G : Matrix n n ℂ, F * Q = Q * F → G * Q = Q * G → F * A * G = Q * (F * A * G) * Q := by
        intro F G hF hG
        calc F * A * G = F * (Q * A * Q) * G := by rw [← hAQ]
          _ = (F * Q) * A * (Q * G) := by simp only [mul_assoc]
          _ = _ := by rw [hF, ← hG]; simp only [mul_assoc]
      have c1 : ∀ F G : Matrix n n ℂ, F * Q = Q * F → G * Q = Q * G → (F * G) * Q = Q * (F * G) := by
        intro F G hF hG; rw [mul_assoc, hG, ← mul_assoc, hF, mul_assoc]
      have hone : (1 : Matrix n n ℂ) * Q = Q * 1 := by simp
      have t1 := s1 (b x) (b y)ᴴ (hbQ x) (hbQ' y)
      have t2 := s1 (b x * (b y)ᴴ) 1 (c1 _ _ (hbQ x) (hbQ' y)) hone
      have t3 := s1 1 ((b y)ᴴ * b x) hone (c1 _ _ (hbQ' y) (hbQ x))
      have t4 := s1 (b y)ᴴ (b x) (hbQ' y) (hbQ x)
      have ee : brk (b x) (brk A (b y)ᴴ) = b x * A * (b y)ᴴ - b x * (b y)ᴴ * A * 1 - 1 * A * ((b y)ᴴ * b x) + (b y)ᴴ * A * b x := by
        unfold brk; noncomm_ring
      rw [ee]; conv_lhs => rw [t1, t2, t3, t4]
      noncomm_ring
    refine (ev_QTQ hQ hS).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have s0 : opN (b y)ᴴ ≤ 1 := (opN_star_le _).trans (hb1 y)
    have s1 : opN (brk A (b y)ᴴ) ≤ 2 * opN A := (brk_opN _ _).trans (by nlinarith [opN_nonneg A])
    refine (brk_opN _ _).trans ?_
    nlinarith [hb1 x, opN_nonneg (b x), opN_nonneg (brk A (b y)ᴴ), opN_nonneg A]
  unfold Lf; rw [ex2, ev_sum]
  calc _ ≤ ∑ x ∈ X, ∑ y ∈ X, ((Nn L)⁻¹)^2 * (4 * opN A * ‖act Q χ‖^2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [ev_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [ev_smul, norm_mul, norm_mul, RCLike.norm_conj, hc, hc, ← pow_two]
        exact mul_le_mul_of_nonneg_left (hterm x y) (sq_nonneg _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
end Letter

/-! ## even operators and the `b_y` -/
section Ev
variable {L : ℕ} [NeZero L]
lemma R_comm {k : Bool} {O : Matrix Loc Loc ℂ} {A' : Site L → FOp L} (h : R (oT L) k O A') {X : Finset (Site L)} {A : FOp L}
    (hA : EvenOn' X A) {y : Site L} (hy : y ∉ X) : A * A' y = A' y * A ∧ A * (A' y)ᴴ = (A' y)ᴴ * A := by
  induction h with
  | one => simp
  | c m => exact ⟨hA.1.2 y hy m, hA.2 y hy m⟩
  | star _ ih => exact ⟨ih.2, by show A * (_ᴴ)ᴴ = (_ᴴ)ᴴ * A; rw [conjTranspose_conjTranspose]; exact ih.1⟩
  | mul _ _ i1 i2 =>
    constructor
    · show A * (_ * _) = _ * _ * A; rw [← mul_assoc, i1.1, mul_assoc, i2.1, mul_assoc]
    · show A * (_ * _)ᴴ = (_ * _)ᴴ * A; rw [conjTranspose_mul, ← mul_assoc, i2.2, mul_assoc, i1.2, mul_assoc]
  | add _ _ i1 i2 =>
    constructor
    · show A * (_ + _) = (_ + _) * A; rw [mul_add, add_mul, i1.1, i2.1]
    · show A * (_ + _)ᴴ = (_ + _)ᴴ * A; rw [conjTranspose_add, mul_add, add_mul, i1.2, i2.2]
  | smul z _ ih =>
    constructor
    · show A * (z • _) = (z • _) * A; rw [mul_smul_comm, smul_mul_assoc, ih.1]
    · show A * (z • _)ᴴ = (z • _)ᴴ * A; rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc, ih.2]
/-- an even operator on `X` commutes with every even one-site operator outside `X` -/
theorem evenOn'_emb {X : Finset (Site L)} {A : FOp L} (hA : EvenOn' X A) {y : Site L} (hy : y ∉ X) {O : Matrix Loc Loc ℂ} (hO : EvL O) :
    A * emb y O = emb y O * A := by
  obtain ⟨A', h⟩ := Po_even (o := oT L) hO
  have e : A' y = emb y O := by have := h.val y; simpa [JP] using this
  rw [← e]; exact (R_comm h hA hy).1
end Ev

/-! ## the bound -/
section Bd
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma ev_b : EvL (kb D.v2 D.v4) := ev_kb hD false true
lemma ev_b' : EvL (kb D.v4 D.v2) := ev_kb hD true false
lemma bb (x y : Site L) (h : x ≠ y) : D.bF x * (D.bF y)ᴴ = (D.bF y)ᴴ * (D.bF x : FOp L) := by
  unfold Local.bF; rw [emb_star]; exact emb_comm h _ _
lemma Qb (x : Site L) : brk (Qop L) (D.bF x)ᴴ = (D.bF x)ᴴ := by
  have hb : (D.bF x : FOp L)ᴴ = emb x (kb D.v4 D.v2) := by unfold Local.bF; rw [emb_star, kb_star]
  rw [hb]; ext s s'
  unfold brk Qop; rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, emb_entry]
  split_ifs with h
  · by_cases h0 : kb D.v4 D.v2 (s x) (s' x) = 0
    · rw [h0]; simp
    · have h4 : D.v4 (s x) ≠ 0 := fun e => h0 (by unfold kb; rw [e]; simp)
      have h2 : D.v2 (s' x) ≠ 0 := fun e => h0 (by unfold kb; rw [e]; simp)
      have a := hD.four _ h4; have c := hD.two _ h2
      have hq : ∀ f : Loc → ℕ, cnt f s + f (s' x) = cnt f s' + f (s x) := by
        intro f; unfold cnt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (s := Finset.univ) (a := x) (fun y => f (s' y)) (Finset.mem_univ x)]
        rw [Finset.sum_congr rfl fun y hy => by rw [h y (Finset.ne_of_mem_erase hy)]]; ring
      have q1 := hq nup; have q2 := hq ndn
      rw [a.1, c.1] at q1; rw [a.2, c.2] at q2
      have q1' : (cnt nup s : ℝ) + 1 = cnt nup s' + 2 := by exact_mod_cast q1
      have q2' : (cnt ndn s : ℝ) + 1 = cnt ndn s' + 2 := by exact_mod_cast q2
      have : qtot L s = qtot L s' + 1 := by unfold qtot; linarith
      rw [this]; push_cast; ring
  · simp
lemma Qbp (p : Site L) : brk (Qop L) (bp D.bF p)ᴴ = (bp D.bF p : FOp L)ᴴ := by
  unfold bp; rw [conjTranspose_smul, conjTranspose_sum]; unfold brk
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]; congr 1; exact Qb hD x
/-- `|⟨[b_p,b_p†]⟩| ≤ 2/N` -/
lemma bb_small {χ : Vec (Fock L)} (h1 : ‖χ‖ = 1) (p : Site L) : ‖ev χ (brk (bp D.bF p) (bp D.bF p)ᴴ)‖ ≤ 2 / Nn L := by
  have hN := Nn_pos (L := L)
  let c : Site L → ℂ := fun x => ((Nn L)⁻¹ : ℂ) * conj (chi p x)
  have hbp : (bp D.bF p : FOp L) = ∑ x, c x • D.bF x := by unfold bp; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  have hcc : ∀ x, c x * conj (c x) = (((Nn L)⁻¹^2 : ℝ) : ℂ) := by
    intro x; show ((Nn L)⁻¹ : ℂ) * conj (chi p x) * conj (((Nn L)⁻¹ : ℂ) * conj (chi p x)) = _
    rw [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
    calc _ = ((Nn L)⁻¹ : ℂ)^2 * (conj (chi p x) * chi p x) := by ring
      _ = _ := by rw [chi_unit]; push_cast; ring
  have e : brk (bp D.bF p) (bp D.bF p)ᴴ = ∑ x, (((Nn L)⁻¹^2 : ℝ) : ℂ) • brk (D.bF x : FOp L) (D.bF x)ᴴ := by
    rw [hbp, conjTranspose_sum]; unfold brk; rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
    · rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, show star (c y) = conj (c y) from rfl, mul_comm (conj (c y)), ← smul_sub, hcc]
    · intro x _ hx
      rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star (c y)), bb hD x y hx, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e, ev_sum]
  have t : ∀ x, ‖ev χ ((((Nn L)⁻¹^2 : ℝ) : ℂ) • brk (D.bF x : FOp L) (D.bF x)ᴴ)‖ ≤ (Nn L)⁻¹^2 * 2 := by
    intro x
    rw [ev_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 : opN (brk (D.bF x : FOp L) (D.bF x)ᴴ) ≤ 2 := by
      refine (brk_opN _ _).trans ?_
      have := bF_opN hD (S := Site L) x; have := (opN_star_le (D.bF x : FOp L)).trans this
      nlinarith [opN_nonneg (D.bF x : FOp L), opN_nonneg (D.bF x : FOp L)ᴴ]
    calc _ ≤ ‖χ‖ * ‖act (brk (D.bF x : FOp L) (D.bF x)ᴴ) χ‖ := norm_inner_le_norm _ _
      _ ≤ ‖χ‖ * (opN (brk (D.bF x : FOp L) (D.bF x)ᴴ) * ‖χ‖) := mul_le_mul_of_nonneg_left (norm_act_le _ _) (norm_nonneg _)
      _ ≤ 2 := by rw [h1]; linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => t x).trans (le_of_eq ?_))
  have hc : ((Finset.univ : Finset (Site L)).card : ℝ) = Nn L := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
  rw [Finset.sum_const, nsmul_eq_mul, hc]; field_simp

set_option maxHeartbeats 2000000 in
/-- the constant of Step 3 -/
theorem bracket_bound {C1 ε1 ε μ qb : ℝ} (h1 : I_1' D C1 ε1) (hε : 0 < ε) (hε1 : ε < ε1) (hL : Even L) (hL4 : 4 ≤ L)
    {χ : Vec (Fock L)} (hχ : ‖χ‖ = 1) (hq : ∀ x, (ev χ (D.qF x)).re ≤ qb) (p : Site L) (g : ℝ) :
    ‖Lf χ (bp D.bF p) (Hmu D L ε μ - (g:ℂ) • 1)‖ ≤ (64 + 2 * |μ| + 4 * C1 * ε + 4 * (C1 / ε) * qb) / Nn L := by
  have hN := Nn_pos (L := L)
  obtain ⟨cL, a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := h1 ε hε hε1 L inferInstance hL hL4 μ
  set B : FOp L := bp D.bF p with hB
  have hb1 : ∀ x : Site L, opN (D.bF x : FOp L) ≤ 1 := fun x => bF_opN hD x
  have comm : ∀ {Y : Finset (Site L)} {A : FOp L}, EvenOn' Y A → ∀ y ∉ Y, A * D.bF y = D.bF y * A ∧ A * (D.bF y)ᴴ = (D.bF y)ᴴ * A := by
    intro Y A hA y hy
    refine ⟨evenOn'_emb hA hy (ev_b hD), ?_⟩
    have : (D.bF y : FOp L)ᴴ = emb y (kb D.v4 D.v2) := by unfold Local.bF; rw [emb_star, kb_star]
    rw [this]; exact evenOn'_emb hA hy (ev_b' hD)
  have hcard : ∀ {k : ℕ} (Y : Fin k → Finset (Site L)) (w : Fin k → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) →
      (∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) ≤ c) → ∑ i, ((Y i).card:ℝ)^2 * w i ≤ Nn L * c := by
    intro k Y w c hw h
    have hc : ((Finset.univ : Finset (Site L)).card : ℝ) = Nn L := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
    calc _ ≤ ∑ i, ∑ x : Site L, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (Y i).card with h0 | h0
          · rw [h0]; simp
          · have : (1:ℝ) ≤ (Y i).card := by exact_mod_cast h0
            nlinarith [mul_nonneg (sq_nonneg ((Y i).card:ℝ)) (hw i)]
      _ = ∑ x : Site L, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) := Finset.sum_comm
      _ ≤ ∑ x : Site L, c := Finset.sum_le_sum fun x _ => h x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]
  -- the six groups of terms
  have t0 : Lf χ B (1 : FOp L) = 0 := Lf_comm (by rw [one_mul, mul_one])
  have ta : ∀ x, Lf χ B (a x) = 0 := by
    intro x; apply Lf_comm
    have hx : a x * (D.bF x)ᴴ = 0 ∧ (D.bF x)ᴴ * a x = 0 := by
      have h2 := (pa x).2.2.2.1
      have q1 : D.qF x * (D.bF x)ᴴ = (0 : FOp L) := by
        have := congrArg conjTranspose (b_q hD (S := Site L) x); rwa [conjTranspose_mul, qF_star, conjTranspose_zero] at this
      have q2 : (D.bF x)ᴴ * D.qF x = (0 : FOp L) := by
        have := congrArg conjTranspose (q_b hD (S := Site L) x); rwa [conjTranspose_mul, qF_star, conjTranspose_zero] at this
      constructor
      · rw [h2, mul_assoc, q1, mul_zero]
      · rw [h2, ← mul_assoc, ← mul_assoc, q2, zero_mul, zero_mul]
    have hall : ∀ y, a x * (D.bF y)ᴴ = (D.bF y)ᴴ * a x := by
      intro y; by_cases hy : y = x
      · subst hy; rw [hx.1, hx.2]
      · exact (comm (pa x).2.1 y (by simpa using hy)).2
    rw [hB]; unfold bp; rw [conjTranspose_smul, conjTranspose_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc, hall]
  have one_act : ‖act (1 : FOp L) χ‖^2 = 1 := by rw [act_one, hχ, one_pow]
  have tE : ‖Lf χ B (Exch D.bF)‖ ≤ 64 / Nn L := by
    unfold Exch
    rw [show -((1/2:ℂ) • ∑ e : Link L, ((D.bF e.fst : FOp L)ᴴ * D.bF e.snd + (D.bF e.snd)ᴴ * D.bF e.fst)) =
      (-(1/2:ℂ)) • ∑ e : Link L, ((D.bF e.fst : FOp L)ᴴ * D.bF e.snd + (D.bF e.snd)ᴴ * D.bF e.fst) by rw [neg_smul]]
    rw [Lf_smul, Lf_sum, norm_mul]
    have each : ∀ l : Link L, ‖Lf χ B ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)‖ ≤ 32 * ((Nn L)⁻¹)^2 * 2 := by
      intro l
      have hb0 : ∀ x y : Site L, x ≠ y → D.bF x * D.bF y = D.bF y * (D.bF x : FOp L) := fun x y h => by unfold Local.bF; exact emb_comm h _ _
      have h := letter (b := (D.bF : Site L → FOp L)) hb1 (bb hD) (A := (D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) (Q := 1)
        (X := l.set) (fun y hy => by
          unfold Link.set at hy; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          have a1 := bb hD y l.fst hy.1; have a2 := bb hD y l.snd hy.2
          have a3 := hb0 y l.fst hy.1; have a4 := hb0 y l.snd hy.2
          have s1 := congrArg conjTranspose a3; have s2 := congrArg conjTranspose a4
          rw [conjTranspose_mul, conjTranspose_mul] at s1 s2
          have r1 := bb hD l.fst y (Ne.symm hy.1); have r2 := bb hD l.snd y (Ne.symm hy.2)
          constructor
          · rw [add_mul, mul_add, mul_assoc, ← a4, ← mul_assoc, ← a1, mul_assoc, mul_assoc, ← a3, ← mul_assoc _ᴴ, ← a2, mul_assoc]
          · rw [add_mul, mul_add, mul_assoc, r2, ← mul_assoc, s1, mul_assoc, mul_assoc, r1, ← mul_assoc (D.bF l.snd)ᴴ, s2, mul_assoc])
        conjTranspose_one (one_mul 1) (fun x => by rw [mul_one, one_mul]) (by rw [one_mul, mul_one]) χ p
      have hc : (l.set.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
      have hc2 : (l.set.card : ℝ)^2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) l.set.card]
      have ho : opN ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) ≤ 2 := by
        have m : ∀ x y : Site L, opN ((D.bF x : FOp L)ᴴ * D.bF y) ≤ 1 := fun x y =>
          (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (hb1 x)) (opN_nonneg _) (hb1 y))
        have := m l.fst l.snd; have := m l.snd l.fst
        exact (opN_add _ _).trans (by linarith)
      rw [one_act, mul_one] at h
      refine h.trans ?_
      have hi : 0 ≤ ((Nn L)⁻¹)^2 := sq_nonneg _
      have : 4 * (l.set.card:ℝ)^2 * opN ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) ≤ 32 * 2 := by
        have := mul_le_mul hc2 ho (opN_nonneg _) (by norm_num : (0:ℝ) ≤ 4); nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hi]
    have hc : ((Finset.univ : Finset (Link L)).card : ℝ) = 2 * Nn L := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]; unfold Nn; push_cast; ring
    have hs := (norm_sum_le Finset.univ fun l : Link L => Lf χ B ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)).trans
      (Finset.sum_le_sum fun l _ => each l)
    rw [Finset.sum_const, nsmul_eq_mul, hc] at hs
    have hh : ‖(-(1/2:ℂ))‖ = 1/2 := by rw [norm_neg]; norm_num
    rw [hh]
    calc _ ≤ 1/2 * (2 * Nn L * (32 * ((Nn L)⁻¹)^2 * 2)) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by field_simp; ring
  have tQ : ‖Lf χ B (Qop L)‖ ≤ 2 / Nn L := by
    unfold Lf; rw [hB, Qbp hD]; exact bb_small hD hχ p
  have tV : ‖∑ i, Lf χ B (VX i)‖ ≤ 4 * C1 * ε / Nn L := by
    have each : ∀ i, ‖Lf χ B (VX i)‖ ≤ 4 * ((Nn L)⁻¹)^2 * (((X' i).card:ℝ)^2 * opN (VX i)) := by
      intro i
      have h := letter (b := (D.bF : Site L → FOp L)) hb1 (bb hD) (A := VX i) (Q := 1) (X := X' i) (comm (pV i).2.1)
        conjTranspose_one (one_mul 1) (fun x => by rw [mul_one, one_mul]) (by rw [one_mul, mul_one]) χ p
      rw [one_act, mul_one] at h; exact h.trans (le_of_eq (by ring))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ 4 * ((Nn L)⁻¹)^2 * (Nn L * (C1 * ε)) := mul_le_mul_of_nonneg_left (hcard X' _ _ (fun i => opN_nonneg _) bV) (by positivity)
      _ = _ := by field_simp
  have hq0 : 0 ≤ qb := by
    refine le_trans ?_ (hq 0); rw [← proj_sq (qF_star _) (qF_sq hD _)]; positivity
  have tD : ‖∑ i, Lf χ B (DX i)‖ ≤ 4 * (C1 / ε) * qb / Nn L := by
    have each : ∀ i, ‖Lf χ B (DX i)‖ ≤ 4 * ((Nn L)⁻¹)^2 * (((X i).card:ℝ)^2 * opN (DX i)) * ∑ x ∈ X i, qb := by
      intro i
      have h := letter (b := (D.bF : Site L → FOp L)) hb1 (bb hD) (A := DX i) (Q := D.QX (X i)) (X := X i) (comm (pD i).2.1)
        (QX_herm D _) (QX_sq hD _) (fun x => b_QX hD x _) (pD i).2.2.2 χ p
      have h2 := (QX_le hD (X i) χ).trans (Finset.sum_le_sum fun x _ => hq x)
      have h3 : 0 ≤ 4 * ((X i).card:ℝ)^2 * opN (DX i) * ((Nn L)⁻¹)^2 := by have := opN_nonneg (DX i); positivity
      exact h.trans ((mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq (by ring)))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
    have h4 : ∑ i, 4 * ((Nn L)⁻¹)^2 * (((X i).card:ℝ)^2 * opN (DX i)) * ∑ x ∈ X i, qb =
        4 * ((Nn L)⁻¹)^2 * qb * ∑ x : Site L, ∑ i, (if x ∈ X i then ((X i).card:ℝ)^2 * opN (DX i) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    have hc : ((Finset.univ : Finset (Site L)).card : ℝ) = Nn L := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
    rw [h4]
    calc _ ≤ 4 * ((Nn L)⁻¹)^2 * qb * ∑ x : Site L, C1 / ε := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => bD x) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]; field_simp
  have total : Lf χ B (Hmu D L ε μ - (g:ℂ) • 1) = Lf χ B (Exch D.bF) + (-(μ:ℂ)) * Lf χ B (Qop L) + ∑ i, Lf χ B (DX i) + ∑ i, Lf χ B (VX i) := by
    have : Hmu D L ε μ - (g:ℂ) • 1 = (cL:ℂ) • 1 + ∑ x, a x + Exch D.bF + (-(μ:ℂ)) • Qop L + ∑ i, DX i + ∑ i, VX i + (-(g:ℂ)) • 1 := by
      rw [e, neg_smul, neg_smul]; abel
    rw [this]; simp only [Lf_add, Lf_smul, Lf_sum, t0, ta, Finset.sum_const_zero, mul_zero, zero_add, add_zero]
  rw [total]
  have n1 : ‖-(μ:ℂ) * Lf χ B (Qop L)‖ ≤ 2 * |μ| / Nn L := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left tQ (abs_nonneg _)).trans (le_of_eq (by ring))
  calc _ ≤ 64 / Nn L + 2 * |μ| / Nn L + 4 * (C1 / ε) * qb / Nn L + 4 * C1 * ε / Nn L :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add tE n1)) tD)) tV)
    _ = _ := by ring
end Bd
#print axioms letter
#print axioms bracket_bound
end FH.HR
