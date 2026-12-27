/-
FH.HX_Glue: configurations of a set cut into two mirror halves, and the reflection inequality for the field energies of Lemma I.6.
-/
import FH.HX_Refl

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-- one-site matrices of `S¹, S²` -/
def σ1 : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1/2
def σ2 : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else if b then Complex.I/2 else -(Complex.I/2)
lemma σ1h : σ1ᴴ = σ1 := by ext a b; cases a <;> cases b <;> simp [σ1]
lemma σ2h : σ2ᴴ = σ2 := by ext a b; cases a <;> cases b <;> simp [σ2, Complex.conj_ofNat, neg_div]

section Emb
variable {S V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
lemma emb_ap (x : S) (O : Matrix V V ℂ) (s s' : S → V) : emb x O s s' = if ∀ y, y ≠ x → s y = s' y then O (s x) (s' x) else 0 := by
  unfold emb prodEmb
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]; simp only [if_true]
  have : ∏ y ∈ Finset.univ.erase x, (if y = x then O else 1) (s y) (s' y) = if ∀ y, y ≠ x → s y = s' y then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy), h y (Finset.ne_of_mem_erase hy), one_apply_eq]
    · push_neg at h; obtain ⟨y, hy, h2⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩) (by rw [if_neg hy, one_apply_ne h2])
  rw [this]; split_ifs <;> simp
lemma emb_star' (x : S) (O : Matrix V V ℂ) : (emb x O : Matrix (S → V) (S → V) ℂ)ᴴ = emb x Oᴴ := by
  ext s s'; rw [conjTranspose_apply, emb_ap, emb_ap]
  have : (∀ y, y ≠ x → s' y = s y) ↔ ∀ y, y ≠ x → s y = s' y := ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  simp only [this]; split_ifs <;> simp [conjTranspose_apply]
lemma emb_cm {x y : S} (h : x ≠ y) (O O' : Matrix V V ℂ) : (emb x O : Matrix (S → V) (S → V) ℂ) * emb y O' = emb y O' * emb x O := by
  ext s s'; rw [mul_apply, mul_apply]
  have key : ∀ (x y : S) (h : x ≠ y) (O O' : Matrix V V ℂ), ∑ t, emb x O s t * emb y O' t s' =
      if ∀ z, z ≠ x → z ≠ y → s z = s' z then O (s x) (s' x) * O' (s y) (s' y) else 0 := by
    intro x y h O O'
    rw [Finset.sum_eq_single (Function.update s x (s' x))]
    · rw [emb_ap, emb_ap, if_pos (fun z hz => by rw [Function.update_of_ne hz])]
      rw [Function.update_self, Function.update_of_ne h.symm]
      have : (∀ z, z ≠ y → Function.update s x (s' x) z = s' z) ↔ ∀ z, z ≠ x → z ≠ y → s z = s' z := by
        constructor
        · intro H z h1 h2; have := H z h2; rwa [Function.update_of_ne h1] at this
        · intro H z h1; by_cases h2 : z = x
          · subst h2; rw [Function.update_self]
          · rw [Function.update_of_ne h2]; exact H z h2 h1
      simp only [this]; split_ifs <;> simp
    · intro t _ ht
      by_contra hne
      have h1 := left_ne_zero_of_mul hne; have h2 := right_ne_zero_of_mul hne
      rw [emb_ap] at h1 h2
      have h1' : ∀ z, z ≠ x → s z = t z := by by_contra hh; rw [if_neg hh] at h1; exact h1 rfl
      have h2' : ∀ z, z ≠ y → t z = s' z := by by_contra hh; rw [if_neg hh] at h2; exact h2 rfl
      apply ht; funext z; by_cases hz : z = x
      · subst hz; rw [Function.update_self]; exact h2' _ h
      · rw [Function.update_of_ne hz]; exact (h1' z hz).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [key x y h, key y x h.symm]
  have : (∀ z, z ≠ x → z ≠ y → s z = s' z) ↔ ∀ z, z ≠ y → z ≠ x → s z = s' z := ⟨fun H z a b => H z b a, fun H z a b => H z b a⟩
  simp only [this, mul_comm]
end Emb

section Sp
variable {V : Type*} [Fintype V] [DecidableEq V]
def S1 (x : V) : Matrix (V → Bool) (V → Bool) ℂ := emb x σ1
def S2 (x : V) : Matrix (V → Bool) (V → Bool) ℂ := emb x σ2
lemma S1h (x : V) : Herm (S1 x) := by unfold Herm S1; rw [emb_star', σ1h]
lemma S2h (x : V) : Herm (S2 x) := by unfold Herm S2; rw [emb_star', σ2h]
lemma S1c (x y : V) : S1 x * S1 y = S1 y * S1 x := by
  by_cases h : x = y
  · rw [h]
  · exact emb_cm h _ _
lemma S2c (x y : V) : S2 x * S2 y = S2 y * S2 x := by
  by_cases h : x = y
  · rw [h]
  · exact emb_cm h _ _
/-- energy of one edge in the field `𝓛f`, with its constant -/
def hh (f : V → ℝ) (x y : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  -(S1 x * S1 y) - S2 x * S2 y - ((f x - f y : ℝ) : ℂ) • (S1 x - S1 y) + ((1/2 * (f x - f y)^2 : ℝ) : ℂ) • 1
lemma hh_symm (f : V → ℝ) (x y : V) : hh f x y = hh f y x := by
  unfold hh; rw [S1c x y, S2c x y, show (1/2 * (f x - f y)^2 : ℝ) = 1/2 * (f y - f x)^2 by ring, show (f x - f y : ℝ) = -(f y - f x) by ring, Complex.ofReal_neg,
    neg_smul, ← smul_neg, neg_sub]
end Sp

/-- a cut of `S` into the halves `H` and `θH` with bond multiplicities `n` and cut multiplicities `w` -/
structure Cut (S H : Type) [Fintype S] [Fintype H] where
  r : H ⊕ H ≃ S
  n : H → H → ℕ
  w : H → ℕ
variable {S H : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H] (q : Cut S H)
namespace Cut
def l (h : H) : S := q.r (Sum.inl h)
def m (h : H) : S := q.r (Sum.inr h)
/-- sum of a symmetric function over the edges -/
def tot {M : Type*} [AddCommMonoid M] (φ : S → S → M) : M :=
  ∑ x, ∑ y, q.n x y • (φ (q.l x) (q.l y) + φ (q.m x) (q.m y)) + ∑ x, q.w x • φ (q.l x) (q.m x)
/-- total energy -/
def HF (f : S → ℝ) : Matrix (S → Bool) (S → Bool) ℂ := q.tot (hh f)
def gl (p : (H → Bool) × (H → Bool)) : S → Bool := fun z => Sum.elim (fun h => p.1 h) (fun h => !p.2 h) (q.r.symm z)
lemma gl_l (p) (h : H) : q.gl p (q.l h) = p.1 h := by simp [gl, l]
lemma gl_m (p) (h : H) : q.gl p (q.m h) = !p.2 h := by simp [gl, m]
lemma lm_cases (z : S) : (∃ h, z = q.l h) ∨ ∃ h, z = q.m h := by
  obtain ⟨u, rfl⟩ := q.r.surjective z
  cases u with
  | inl h => exact Or.inl ⟨h, rfl⟩
  | inr h => exact Or.inr ⟨h, rfl⟩
def glE : ((H → Bool) × (H → Bool)) ≃ (S → Bool) where
  toFun := q.gl
  invFun s := (fun h => s (q.l h), fun h => !s (q.m h))
  left_inv p := by ext h <;> simp [gl_l, gl_m]
  right_inv s := by
    funext z; rcases q.lm_cases z with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [gl_l]
    · rw [gl_m]; simp
/-- `M = A ⊗ Bᵀ` in the glued basis -/
def Fac (M : Matrix (S → Bool) (S → Bool) ℂ) (A B : Matrix (H → Bool) (H → Bool) ℂ) : Prop :=
  ∀ s t s' t', M (q.gl (s, t)) (q.gl (s', t')) = A s s' * B t' t
lemma Fac.mul {M M' : Matrix (S → Bool) (S → Bool) ℂ} {A B A' B' : Matrix (H → Bool) (H → Bool) ℂ} (h : q.Fac M A B) (h' : q.Fac M' A' B') :
    q.Fac (M * M') (A * A') (B' * B) := by
  intro s t s' t'
  rw [mul_apply, ← q.glE.sum_comp, Fintype.sum_prod_type, mul_apply, mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  show M _ (q.gl (a, b)) * M' (q.gl (a, b)) _ = _
  rw [h, h']; ring
lemma fac_l {O : Matrix Bool Bool ℂ} (x : H) : q.Fac (emb (q.l x) O) (emb x O) 1 := by
  intro s t s' t'
  rw [emb_ap, emb_ap, gl_l, gl_l, one_apply]
  have e : (∀ y, y ≠ q.l x → q.gl (s, t) y = q.gl (s', t') y) ↔ (∀ y, y ≠ x → s y = s' y) ∧ t' = t := by
    constructor
    · intro h; constructor
      · intro y hy; have := h (q.l y) (fun e => hy (by simpa [l] using e)); rwa [gl_l, gl_l] at this
      · funext y; have := h (q.m y) (fun e => by simp [l, m] at e); rw [gl_m, gl_m] at this; simpa using this.symm
    · rintro ⟨h1, h2⟩ y hy; rcases q.lm_cases y with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [gl_l, gl_l]; exact h1 h (fun e => hy (by rw [e]))
      · rw [gl_m, gl_m, h2]
  simp only [e]
  by_cases a : ∀ y, y ≠ x → s y = s' y <;> by_cases b : t' = t <;> simp [a, b]
lemma fac_m {O : Matrix Bool Bool ℂ} (hO : ∀ a b, O (!a) (!b) = O b a) (x : H) : q.Fac (emb (q.m x) O) 1 (emb x O) := by
  intro s t s' t'
  rw [emb_ap, emb_ap, gl_m, gl_m, one_apply]
  have e : (∀ y, y ≠ q.m x → q.gl (s, t) y = q.gl (s', t') y) ↔ (∀ y, y ≠ x → t' y = t y) ∧ s = s' := by
    constructor
    · intro h; constructor
      · intro y hy; have := h (q.m y) (fun e => hy (by simpa [m] using e)); rw [gl_m, gl_m] at this; simpa using this.symm
      · funext y; have := h (q.l y) (fun e => by simp [l, m] at e); rwa [gl_l, gl_l] at this
    · rintro ⟨h1, h2⟩ y hy; rcases q.lm_cases y with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [gl_l, gl_l, h2]
      · rw [gl_m, gl_m]; exact congrArg _ (h1 h (fun e => hy (by rw [e]))).symm
  simp only [e, hO]
  by_cases a : ∀ y, y ≠ x → t' y = t y <;> by_cases b : s = s' <;> simp [a, b]
lemma fac_one : q.Fac 1 1 1 := by
  intro s t s' t'
  rw [one_apply, one_apply, one_apply]
  have : (q.gl (s, t) = q.gl (s', t')) ↔ s = s' ∧ t' = t := by
    rw [show q.gl (s, t) = q.glE (s, t) from rfl, show q.gl (s', t') = q.glE (s', t') from rfl, q.glE.injective.eq_iff, Prod.mk.injEq]
    exact and_congr Iff.rfl eq_comm
  simp only [this]; by_cases a : s = s' <;> by_cases b : t' = t <;> simp [a, b]
/-- matrix of a vector -/
def mt (ψ : Vec (S → Bool)) : Matrix (H → Bool) (H → Bool) ℂ := fun s t => ψ (q.gl (s, t))
def vc (C : Matrix (H → Bool) (H → Bool) ℂ) : Vec (S → Bool) := WithLp.toLp 2 fun z => let p := q.glE.symm z; C p.1 p.2
lemma mt_vc (C) : q.mt (q.vc C) = C := by
  ext s t; show (let p := q.glE.symm (q.glE (s, t)); C p.1 p.2) = _; rw [Equiv.symm_apply_apply]
lemma ev_fac {M : Matrix (S → Bool) (S → Bool) ℂ} {A B : Matrix (H → Bool) (H → Bool) ℂ} (h : q.Fac M A B) (ψ : Vec (S → Bool)) :
    (ev ψ M).re = tq (q.mt ψ) A B := by
  unfold ev tq; congr 1
  rw [PiLp.inner_apply, ← q.glE.sum_comp, Fintype.sum_prod_type]
  have : ∀ s t, (inner ℂ (ψ (q.glE (s, t))) (act M ψ (q.glE (s, t))) : ℂ) = ∑ s', ∑ t', conj (q.mt ψ s t) * A s s' * q.mt ψ s' t' * B t' t := by
    intro s t
    rw [RCLike.inner_apply, act_apply, ← q.glE.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t' _ => ?_
    show M (q.gl (s, t)) (q.gl (s', t')) * q.mt ψ s' t' * conj (q.mt ψ s t) = _
    rw [h]; ring
  simp only [this]
  unfold trace; simp only [diag_apply, mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
  have e : ∀ s, ∑ s', ∑ t', conj (q.mt ψ s t) * A s s' * q.mt ψ s' t' * B t' t = ∑ t', ∑ s', conj (q.mt ψ s t) * A s s' * q.mt ψ s' t' * B t' t := fun s => Finset.sum_comm
  simp only [e]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.sum_comm]; rfl
lemma norm_mt (ψ : Vec (S → Bool)) : ‖ψ‖^2 = tq (q.mt ψ) 1 1 := by
  rw [← q.ev_fac q.fac_one, ev, act_one, inner_self_eq_norm_sq_to_K]
  show _ = (((‖ψ‖ : ℝ) : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
end Cut
section tqlin
variable {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℂ)
lemma tq_add1 (A A' B : Matrix n n ℂ) : tq C (A + A') B = tq C A B + tq C A' B := by unfold tq; rw [mul_add, add_mul, add_mul, trace_add, Complex.add_re]
lemma tq_add2 (A B B' : Matrix n n ℂ) : tq C A (B + B') = tq C A B + tq C A B' := by unfold tq; rw [mul_add, trace_add, Complex.add_re]
lemma tq_sm1 (c : ℝ) (A B : Matrix n n ℂ) : tq C ((c : ℂ) • A) B = c * tq C A B := by
  unfold tq; rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
lemma tq_sm2 (c : ℝ) (A B : Matrix n n ℂ) : tq C A ((c : ℂ) • B) = c * tq C A B := by
  unfold tq; rw [mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
lemma tq_neg1 (A B : Matrix n n ℂ) : tq C (-A) B = - tq C A B := by have := tq_sm1 C (-1) A B; simpa using this
lemma tq_neg2 (A B : Matrix n n ℂ) : tq C A (-B) = - tq C A B := by have := tq_sm2 C (-1) A B; simpa using this
lemma tq_sub1 (A A' B : Matrix n n ℂ) : tq C (A - A') B = tq C A B - tq C A' B := by rw [sub_eq_add_neg, tq_add1, tq_neg1]; ring
lemma tq_sub2 (A B B' : Matrix n n ℂ) : tq C A (B - B') = tq C A B - tq C A B' := by rw [sub_eq_add_neg, tq_add2, tq_neg2]; ring
lemma tq_zero1 (B : Matrix n n ℂ) : tq C 0 B = 0 := by simp [tq]
lemma tq_zero2 (A : Matrix n n ℂ) : tq C A 0 = 0 := by simp [tq]
lemma tq_sum1 {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) : tq C (∑ i ∈ s, A i) B = ∑ i ∈ s, tq C (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tq_zero1]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tq_add1, ih]
lemma tq_sum2 {ι : Type*} (s : Finset ι) (A : Matrix n n ℂ) (B : ι → Matrix n n ℂ) : tq C A (∑ i ∈ s, B i) = ∑ i ∈ s, tq C A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tq_zero2]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tq_add2, ih]
end tqlin
namespace Cut
/-- one-sided part -/
def XX (g : H → ℝ) : Matrix (H → Bool) (H → Bool) ℂ :=
  ∑ x, ∑ y, ((q.n x y : ℝ) : ℂ) • hh g x y + ∑ x, ((q.w x : ℝ) : ℂ) • (((1/2 * (g x)^2 : ℝ) : ℂ) • (1 : Matrix (H → Bool) (H → Bool) ℂ) - ((g x : ℝ) : ℂ) • S1 x)
/-- couplings -/
def AA (g : H → ℝ) (i : H × Bool) : Matrix (H → Bool) (H → Bool) ℂ := if i.2 then S2 i.1 else S1 i.1 - ((g i.1 : ℝ) : ℂ) • 1
def ww (i : H × Bool) : ℝ := q.w i.1
lemma AA_h (g : H → ℝ) (i : H × Bool) : Herm (AA g i) := by
  unfold AA; split_ifs
  · exact S2h _
  · exact (S1h _).sub (herm_one.rsmul _)
lemma s1o : ∀ a b, σ1 (!a) (!b) = σ1 b a := by intro a b; cases a <;> cases b <;> rfl
lemma s2o : ∀ a b, σ2 (!a) (!b) = σ2 b a := by intro a b; cases a <;> cases b <;> rfl
variable (ψ : Vec (S → Bool)) (f : S → ℝ)
lemma ev_neg' {n : Type*} [Fintype n] [DecidableEq n] (χ : Vec n) (A : Matrix n n ℂ) : ev χ (-A) = - ev χ A := by have := ev_smul χ (-1) A; simpa using this
lemma ev_sub' {n : Type*} [Fintype n] [DecidableEq n] (χ : Vec n) (A B : Matrix n n ℂ) : ev χ (A - B) = ev χ A - ev χ B := by rw [sub_eq_add_neg, ev_add, ev_neg']; ring
lemma ev_ll (x y : H) : (ev ψ (hh f (q.l x) (q.l y))).re = tq (q.mt ψ) (hh (fun h => f (q.l h)) x y) 1 := by
  have a := q.ev_fac ((q.fac_l (O := σ1) x).mul q (q.fac_l (O := σ1) y)) ψ
  have b := q.ev_fac ((q.fac_l (O := σ2) x).mul q (q.fac_l (O := σ2) y)) ψ
  have c := q.ev_fac (q.fac_l (O := σ1) x) ψ
  have d := q.ev_fac (q.fac_l (O := σ1) y) ψ
  have e := q.ev_fac q.fac_one ψ
  rw [mul_one] at a b
  unfold hh; rw [ev_add, ev_sub', ev_sub', ev_neg', ev_smul, ev_smul, ev_sub']
  simp only [tq_add1, tq_sub1, tq_neg1, tq_sm1, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul]
  unfold S1 S2; rw [a, b, c, d, e]
lemma ev_mm (x y : H) : (ev ψ (hh f (q.m x) (q.m y))).re = tq (q.mt ψ) 1 (hh (fun h => f (q.m h)) x y) := by
  have a := q.ev_fac ((q.fac_m s1o x).mul q (q.fac_m s1o y)) ψ
  have b := q.ev_fac ((q.fac_m s2o x).mul q (q.fac_m s2o y)) ψ
  have c := q.ev_fac (q.fac_m s1o x) ψ
  have d := q.ev_fac (q.fac_m s1o y) ψ
  have e := q.ev_fac q.fac_one ψ
  rw [mul_one] at a b
  unfold hh; rw [ev_add, ev_sub', ev_sub', ev_neg', ev_smul, ev_smul, ev_sub', S1c x y, S2c x y]
  simp only [tq_add2, tq_sub2, tq_neg2, tq_sm2, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul]
  unfold S1 S2; rw [a, b, c, d, e]
lemma ev_lm (x : H) : (ev ψ (hh f (q.l x) (q.m x))).re = 
    tq (q.mt ψ) (((1/2 * (f (q.l x))^2 : ℝ) : ℂ) • (1 : Matrix (H → Bool) (H → Bool) ℂ) - ((f (q.l x) : ℝ) : ℂ) • S1 x) 1
    + tq (q.mt ψ) 1 (((1/2 * (f (q.m x))^2 : ℝ) : ℂ) • (1 : Matrix (H → Bool) (H → Bool) ℂ) - ((f (q.m x) : ℝ) : ℂ) • S1 x)
    - (tq (q.mt ψ) (S1 x - ((f (q.l x) : ℝ) : ℂ) • 1) (S1 x - ((f (q.m x) : ℝ) : ℂ) • 1) + tq (q.mt ψ) (S2 x) (S2 x)) := by
  have a := q.ev_fac ((q.fac_l (O := σ1) x).mul q (q.fac_m s1o x)) ψ
  have b := q.ev_fac ((q.fac_l (O := σ2) x).mul q (q.fac_m s2o x)) ψ
  have c := q.ev_fac (q.fac_l (O := σ1) x) ψ
  have d := q.ev_fac (q.fac_m s1o x) ψ
  have e := q.ev_fac q.fac_one ψ
  rw [mul_one] at a b
  unfold hh; rw [ev_add, ev_sub', ev_sub', ev_neg', ev_smul, ev_smul, ev_sub']
  simp only [tq_sub1, tq_sm1, tq_sub2, tq_sm2, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul]
  unfold S1 S2; rw [a, b, c, d, e]; ring
/-- energy in matrix form -/
theorem ev_HF : (ev ψ (q.HF f)).re = En (q.XX fun h => f (q.l h)) (q.XX fun h => f (q.m h)) q.ww (AA fun h => f (q.l h)) (AA fun h => f (q.m h)) (q.mt ψ) := by
  have nsm : ∀ (k : ℕ) (M : Matrix (S → Bool) (S → Bool) ℂ), (ev ψ (k • M)).re = k * (ev ψ M).re := fun k M => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, ev_smul]; have := Complex.re_ofReal_mul (k:ℝ) (ev ψ M); simpa using this
  unfold HF tot
  rw [ev_add, ev_sum, ev_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]
  simp only [ev_sum, Complex.re_sum, nsm, ev_add, Complex.add_re, ev_ll, ev_mm, ev_lm]
  unfold En XX ww
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, AA, if_true, Bool.false_eq_true, if_false]
  rw [tq_add1, tq_add2, tq_sum1, tq_sum1, tq_sum2, tq_sum2]
  simp only [tq_sum1, tq_sum2, tq_sm1, tq_sm2]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
/-- the two reflected fields -/
def fl : S → ℝ := fun z => Sum.elim (fun h => f (q.l h)) (fun h => f (q.l h)) (q.r.symm z)
def fm : S → ℝ := fun z => Sum.elim (fun h => f (q.m h)) (fun h => f (q.m h)) (q.r.symm z)
lemma fl_l (h) : q.fl f (q.l h) = f (q.l h) := by simp [fl, l]
lemma fl_m (h) : q.fl f (q.m h) = f (q.l h) := by simp [fl, m]
lemma fm_l (h) : q.fm f (q.l h) = f (q.m h) := by simp [fm, l]
lemma fm_m (h) : q.fm f (q.m h) = f (q.m h) := by simp [fm, m]
/-- (I15) for vectors, with the commutation used in (a) -/
theorem refl (hψ : ‖ψ‖ = 1) : ∃ φ χ : Vec (S → Bool), ‖φ‖ = 1 ∧ ‖χ‖ = 1 ∧
    (∀ f : S → ℝ, ((ev φ (q.HF (q.fl f))).re + (ev χ (q.HF (q.fm f))).re) / 2 ≤ (ev ψ (q.HF f)).re) ∧
    ∀ M, (q.mt ψ * (q.mt ψ)ᴴ) * M = M * (q.mt ψ * (q.mt ψ)ᴴ) → q.mt φ * M = M * q.mt φ := by
  obtain ⟨P, R, h1, h2, h3, h4⟩ := refl_step (q.mt ψ)
  have nm : ∀ C, tq C 1 1 = tq (q.mt ψ) 1 1 → ‖q.vc C‖ = 1 := by
    intro C hC
    have := q.norm_mt (q.vc C); rw [mt_vc, hC, ← norm_mt, hψ, one_pow] at this
    nlinarith [norm_nonneg (q.vc C)]
  refine ⟨q.vc P, q.vc R, nm P h1, nm R h2, ?_, by rw [mt_vc]; exact h4⟩
  intro f
  rw [ev_HF, ev_HF, ev_HF, mt_vc, mt_vc]
  simp only [fl_l, fl_m, fm_l, fm_m]
  exact h3 _ _ _ _ _ (fun i => Nat.cast_nonneg _) (AA_h _) (AA_h _)
end Cut
#print axioms Cut.refl
end FH.HX
