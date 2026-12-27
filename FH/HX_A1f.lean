/-
FH.HX_A1f: sectors, scalar products, and matrices as trees (Lemma A.1).
-/
import FH.HX_A1e

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

namespace T
/-- every nonzero leaf has exactly `N` occupied levels among those selected by `p` -/
def pd (t : T) : (ℕ → Bool) → ℕ → Bool := T.rec (fun _ _ => true) (fun _ _ N => Nat.beq N 0)
  (fun _ b' a b p N => a (fun i => p (i+1)) N && Bool.casesOn (p 0) (b (fun i => p (i+1)) N) (Nat.casesOn N (T.casesOn b' true (fun _ => false) fun _ _ => false) fun N => b (fun i => p (i+1)) N)) t
lemma pd_spec (n : ℕ) (t : T) (hw : wf t n = true) (p : ℕ → Bool) (N : ℕ) (h : pd t p N = true) (f : ℕ → Bool) (hf : ev t f ≠ 0) :
    ∑ i ∈ Finset.range n, (if p i = true ∧ f i = true then 1 else 0) = N := by
  induction t generalizing n p N f with
  | o => exact absurd rfl hf
  | l z =>
    have : n = 0 := Nat.eq_of_beq_eq_true hw
    subst this; simp; exact (Nat.eq_of_beq_eq_true h).symm
  | n a b ia ib =>
    cases n with
    | zero => exact absurd hw (by simp [wf])
    | succ n =>
      have h' : (wf a n && wf b n) = true := hw
      rw [Bool.and_eq_true] at h'
      have h2 : (pd a (fun i => p (i+1)) N && _) = true := h
      rw [Bool.and_eq_true] at h2
      obtain ⟨h3, h4⟩ := h2
      rw [Finset.sum_range_succ']
      rw [ev_n] at hf
      by_cases f0 : f 0 = true
      · rw [if_pos f0] at hf
        cases hp : p 0 with
        | false => rw [hp] at h4; have := ib n h'.2 _ N h4 _ hf; simp [this]
        | true =>
          rw [hp] at h4
          cases N with
          | zero => exfalso; cases b with
            | o => exact hf rfl
            | l z => exact absurd h4 (by simp)
            | n c d => exact absurd h4 (by simp)
          | succ N => have := ib n h'.2 _ N h4 _ hf; rw [this]; simp [f0]
      · rw [if_neg f0] at hf
        have := ia n h'.1 _ N h3 _ hf; rw [this]; simp [f0]
lemma ev_congr (n : ℕ) (t : T) (hw : wf t n = true) {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) : ev t f = ev t g := by
  induction t generalizing n f g with
  | o => rfl
  | l z => rfl
  | n a b ia ib =>
    cases n with
    | zero => exact absurd hw (by simp [wf])
    | succ n =>
      have h' : (wf a n && wf b n) = true := hw
      rw [Bool.and_eq_true] at h'
      rw [ev_n, ev_n, h 0 (by omega), ia n h'.1 fun i hi => h (i+1) (by omega), ib n h'.2 fun i hi => h (i+1) (by omega)]
/-- tree of the identity on `n` modes, second index after the first -/
def idt (m : ℕ) : (T → T) → T := Nat.rec (fun k => k (l 1)) (fun _ r k => n (r fun t => k (n t o)) (r fun t => k (n o t))) m
lemma ev_idt (n : ℕ) (k : T → T) (m : ℕ) (p : ℕ → Bool) (hk : ∀ t f, ev (k t) f = if ∀ i < m, f i = p i then ev t (fun i => f (i+m)) else 0) (f : ℕ → Bool) :
    ev (idt n k) f = if (∀ i < m, f (n+i) = p i) ∧ (∀ i < n, f i = f (n + m + i)) then 1 else 0 := by
  induction n generalizing k m p f with
  | zero => show ev (k (l 1)) f = _; rw [hk]; simp
  | succ n ih =>
    have step : ∀ b : Bool, (∀ t f, ev (k (if b then T.n o t else T.n t o)) f = if ∀ i < m+1, f i = (if i = m then b else p i) then ev t (fun i => f (i+(m+1))) else 0) := by
      intro b t f; rw [hk]
      have e : (∀ i < m+1, f i = (if i = m then b else p i)) ↔ (∀ i < m, f i = p i) ∧ f m = b := by
        constructor
        · intro h; exact ⟨fun i hi => by have := h i (by omega); rwa [if_neg (by omega)] at this, by have := h m (by omega); rwa [if_pos rfl] at this⟩
        · rintro ⟨h1, h2⟩ i hi; split_ifs with c
          · rw [c, h2]
          · exact h1 i (by omega)
      by_cases h1 : ∀ i < m, f i = p i
      · rw [if_pos h1]
        have sh : (fun i => (fun i => f (i+m)) (i+1)) = fun i => f (i + (m+1)) := by funext i; show f (i+1+m) = _; congr 1; omega
        by_cases h2 : f m = b
        · rw [if_pos (e.mpr ⟨h1, h2⟩)]
          cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> rw [ev_n, sh] <;> simp only [zero_add] <;> rw [h2] <;> simp
        · rw [if_neg fun a => h2 (e.mp a).2]
          cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> rw [ev_n] <;> simp only [zero_add] <;> simp at h2 <;> rw [h2] <;> simp
      · rw [if_neg h1, if_neg fun a => h1 (e.mp a).1]
    have g : ∀ b : Bool, f 0 = b → ev (idt n fun t => k (if b then T.n o t else T.n t o)) (fun i => f (i+1)) = if (∀ i < m, f (n+1+i) = p i) ∧ (∀ i < n+1, f i = f (n + 1 + m + i)) then 1 else 0 := by
      intro b hb; rw [ih _ (m+1) _ (step b)]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := h1 i (by omega); rw [if_neg (by omega)] at this; rw [← this]; congr 1; omega
        · cases i with
          | zero => have := h1 m (by omega); rw [if_pos rfl] at this; rw [hb, ← this]; congr 1; omega
          | succ i => have := h2 i (by omega); simp only at this; rw [this]; congr 1; omega
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · split_ifs with c
          · rw [← hb, h2 0 (by omega), c]; congr 1; omega
          · rw [← h1 i (by omega)]; congr 1; omega
        · show f (i+1) = _; rw [h2 (i+1) (by omega)]; congr 1; omega
    show ev (T.n (idt n fun t => k (T.n t o)) (idt n fun t => k (T.n o t))) f = _
    rw [ev_n]
    split_ifs with h0 h1 h1
    · have := g true h0; rwa [if_pos h1] at this
    · have := g true h0; rwa [if_neg h1] at this
    · have := g false (by simpa using h0); rwa [if_pos h1] at this
    · have := g false (by simpa using h0); rwa [if_neg h1] at this
def ID : T := idt 8 fun t => t
open scoped Classical in
lemma ev_ID (f : ℕ → Bool) : ev ID f = if ∀ i < 8, f i = f (8+i) then 1 else 0 := by
  rw [ID, ev_idt 8 (fun t => t) 0 (fun _ => false) (fun t f => by simp)]; 
  have e : ((∀ i < 0, f (8+i) = false) ∧ ∀ i < 8, f i = f (8+0+i)) ↔ ∀ i < 8, f i = f (8+i) := by simp
  by_cases h : ∀ i < 8, f i = f (8+i)
  · rw [if_pos h]; exact if_pos (e.mpr h)
  · rw [if_neg h]; exact if_neg fun a => h (e.mp a)
end T
open T
/-! ## Scalar products -/
def z0 : ℕ → Bool := fun _ => false
abbrev U1 := Unit → Loc
lemma mord_lt (m : LMode) : mord m < 8 := (by decide : ∀ m : LMode, mord m < 8) m
lemma md_of (m : LMode) : md (mord m) = m := ((md_inj m (mord m) (mord_lt m)).mpr rfl).symm
def φ1 : U1 ≃ (Fin 8 → Bool) where
  toFun s i := s () (md i)
  invFun f := fun _ m => f ⟨mord m, mord_lt m⟩
  left_inv s := by funext x m; show s () (md (mord m)) = _; rw [md_of]
  right_inv f := by funext i; show f ⟨mord (md i), _⟩ = _; congr 1; exact Fin.ext (md_mord i i.2)
def φ2 : (Bool → Loc) ≃ (Fin 16 → Bool) where
  toFun s i := s (decide (8 ≤ i.val)) (md i)
  invFun f := fun x m => f ⟨(if x then 8 else 0) + mord m, by have := mord_lt m; split_ifs <;> omega⟩
  left_inv s := by
    funext x m; have := mord_lt m; cases x
    · show s (decide (8 ≤ 0 + mord m)) (md (0 + mord m)) = _; rw [zero_add, md_of, decide_eq_false (by omega)]
    · show s (decide (8 ≤ 8 + mord m)) (md (8 + mord m)) = _; rw [add_comm, md_add, md_of, decide_eq_true (by omega)]
  right_inv f := by
    funext i; show f _ = _; congr 1; apply Fin.ext; show (if decide (8 ≤ i.val) = true then 8 else 0) + mord (md i) = i
    by_cases h : 8 ≤ i.val
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' h; have := i.2
      rw [ha, md_add, md_mord a (by omega), if_pos (by simp)]; omega
    · rw [md_mord _ (by omega), if_neg (by simpa using h), zero_add]
lemma β1_xt (s : U1) : β1 z0 s = xt (φ1 s) := by funext i; unfold β1 xt; split_ifs <;> rfl
lemma β2_xt (s : Bool → Loc) : β2 s = xt (φ2 s) := by funext i; unfold β2 xt; split_ifs <;> rfl
lemma inner_tr {X : Type} [Fintype X] [DecidableEq X] (N : ℕ) (β : X → ℕ → Bool) (φ : X ≃ (Fin N → Bool)) (h : ∀ s, β s = xt (φ s)) (t u : T)
    (ht : wf t N = true) (hu : wf u N = true) : (inner ℂ (WithLp.toLp 2 fun s => ((ev t (β s) : ℤ) : ℂ) : EuclideanSpace ℂ X) (WithLp.toLp 2 fun s => ((ev u (β s) : ℤ) : ℂ)) : ℂ) = ((ip t u : ℤ) : ℂ) := by
  rw [← ip_eq N t u ht hu, PiLp.inner_apply, ← φ.sum_comp]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [RCLike.inner_apply, ← h s]; show ((ev u (β s) : ℤ) : ℂ) * (starRingEnd ℂ) ((ev t (β s) : ℤ) : ℂ) = _; simp [mul_comm]
lemma inner1 (t u : T) (ht : wf t 8 = true) (hu : wf u 8 = true) : (inner ℂ (tv1 (β1 z0) t) (tv1 (β1 z0) u) : ℂ) = ((ip t u : ℤ) : ℂ) := inner_tr 8 _ φ1 β1_xt t u ht hu
lemma inner2 (t u : T) (ht : wf t 16 = true) (hu : wf u 16 = true) : (inner ℂ (tv1 β2 t) (tv1 β2 u) : ℂ) = ((ip t u : ℤ) : ℂ) := inner_tr 16 _ φ2 β2_xt t u ht hu
lemma nsq_of {n : Type} [Fintype n] {v : Vec n} {k : ℤ} (h : (inner ℂ v v : ℂ) = ((k:ℤ):ℂ)) : ‖v‖^2 = (k:ℝ) := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have := congrArg Complex.re h; rw [← Complex.ofReal_intCast, Complex.ofReal_re] at this; rw [← this]
  norm_cast
lemma nsq1 (t : T) (ht : wf t 8 = true) : ‖tv1 (β1 z0) t‖^2 = (ip t t : ℤ) := nsq_of (inner1 t t ht ht)
lemma nsq2 (t : T) (ht : wf t 16 = true) : ‖tv1 β2 t‖^2 = (ip t t : ℤ) := nsq_of (inner2 t t ht ht)

/-! ## Matrices as trees -/
def mt (t : T) : Matrix U1 U1 ℂ := fun s s' => ((ev t (β1 (β1 z0 s') s) : ℤ) : ℂ)
lemma mt_ad (t u : T) : mt (ad t u) = mt t + mt u := by ext s s'; show ((ev _ _ : ℤ):ℂ) = _ + _; rw [ev_ad]; push_cast; rfl
lemma mt_sm (z : ℤ) (t : T) : mt (sm z t) = (z:ℂ) • mt t := by ext s s'; show ((ev _ _ : ℤ):ℂ) = _ * _; rw [ev_sm]; push_cast; rfl
lemma mt_run (e : OE) (he : e.ok 8) (t : T) : mt (e.run t) = e.den o1 dc1 * mt t := by
  ext s s'
  have h := congrFun (congrArg (fun v : Vec U1 => (v : U1 → ℂ)) (act_den (β1_BM (β1 z0 s')) e he t)) s
  have h' : act (e.den o1 dc1) (tv1 (β1 (β1 z0 s')) t) s = tv1 (β1 (β1 z0 s')) (e.run t) s := h
  rw [act_apply] at h'
  rw [Matrix.mul_apply]; exact h'.symm
lemma mt_ID : mt ID = 1 := by
  ext s s'; show ((ev _ _ : ℤ):ℂ) = _; classical rw [ev_ID, one_apply]
  have : (∀ i < 8, β1 (β1 z0 s') s i = β1 (β1 z0 s') s (8+i)) ↔ s = s' := by
    constructor
    · intro h; funext x m
      have := h (mord m) (mord_lt m)
      unfold β1 at this; rw [if_pos (mord_lt m), if_neg (by omega), Nat.add_sub_cancel_left, if_pos (mord_lt m), md_of] at this
      exact this
    · rintro rfl i hi; unfold β1; rw [if_pos hi, if_neg (by omega), Nat.add_sub_cancel_left, if_pos hi]
  by_cases h : s = s'
  · rw [if_pos (this.mpr h), if_pos h]; simp
  · rw [if_neg (fun a => h (this.mp a)), if_neg h]; simp
lemma mt_tn (t u : T) (ht : wf t 8 = true) : mt (tn t u) = fun s s' => ((ev t (β1 z0 s) : ℤ) : ℂ) * ((ev u (β1 z0 s') : ℤ):ℂ) := by
  ext s s'; show ((ev _ _ : ℤ):ℂ) = _; rw [ev_tn 8 t u ht, ev_congr 8 t ht (g := β1 z0 s) (fun i hi => by unfold β1; rw [if_pos hi, if_pos hi])]
  have : (fun i => β1 (β1 z0 s') s (i+8)) = β1 z0 s' := by funext i; show (if i + 8 < 8 then _ else _) = _; rw [if_neg (by omega), Nat.add_sub_cancel]
  rw [this]; push_cast; rfl
/-- `⟨w| t⊗t |w⟩ = |⟨t|w⟩|²` -/
lemma ev_mt_tn (t : T) (ht : wf t 8 = true) (w : Vec U1) : ev w (mt (tn t t)) = ((‖(inner ℂ (tv1 (β1 z0) t) w : ℂ)‖^2 : ℝ) : ℂ) := by
  have : act (mt (tn t t)) w = (inner ℂ (tv1 (β1 z0) t) w : ℂ) • tv1 (β1 z0) t := by
    ext s; rw [act_apply, mt_tn t t ht, PiLp.smul_apply, PiLp.inner_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [RCLike.inner_apply]; show _ * _ * w s' = w s' * (starRingEnd ℂ) ((ev t (β1 z0 s') : ℤ) : ℂ) * ((ev t (β1 z0 s) : ℤ) : ℂ)
    simp; ring
  unfold HI.ev; rw [this, inner_smul_right, ← inner_conj_symm w, RCLike.mul_conj]; norm_cast
/-- Frobenius bound -/
lemma ev_mt_le (t : T) (ht : wf t 16 = true) (w : Vec U1) : |(ev w (mt t)).re| ≤ Real.sqrt (ip t t : ℤ) * ‖w‖^2 := by
  have fro : ‖act (mt t) w‖^2 ≤ (ip t t : ℤ) * ‖w‖^2 := by
    have e1 : ((ip t t : ℤ):ℝ) = ∑ s : U1, ∑ s' : U1, ‖mt t s s'‖^2 := by
      let ψ : U1 × U1 ≃ (Bool → Loc) := ⟨fun p b => if b then p.2 () else p.1 (), fun s => (fun _ => s false, fun _ => s true), fun p => rfl, fun s => by funext b; cases b <;> rfl⟩
      rw [← ip_eq 16 t t ht ht, ← φ2.sum_comp, ← ψ.sum_comp, Fintype.sum_prod_type]; push_cast
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
      rw [← β2_xt]
      have : β2 (ψ (s, s')) = β1 (β1 z0 s') s := by
        funext i; unfold β2 β1
        by_cases h1 : i < 8
        · rw [if_pos (by omega), if_pos h1]; simp [ψ, show ¬ 8 ≤ i by omega]
        · rw [if_neg h1]; by_cases h2 : i < 16
          · rw [if_pos h2, if_pos (by omega)]; obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h1); rw [md_add]; simp [ψ]
          · rw [if_neg h2, if_neg (by omega)]; rfl
      rw [this]; show _ = ‖((ev t _ : ℤ):ℂ)‖^2; rw [Complex.norm_intCast, sq_abs]; ring
    rw [e1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [act_apply]
    calc ‖∑ s', mt t s s' * w s'‖^2 ≤ (∑ s', ‖mt t s s'‖ * ‖w s'‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s' _ => norm_mul (mt t s s') (w s')))) 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : ‖act (mt t) w‖ ≤ Real.sqrt (ip t t : ℤ) * ‖w‖ := by
    have := Real.sqrt_le_sqrt fro
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this; exact this
  unfold HI.ev
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  nlinarith [norm_nonneg w]
end FH.HX
#print axioms FH.HX.ev_mt_le
#print axioms FH.HX.mt_ID
#print axioms FH.HX.mt_run
