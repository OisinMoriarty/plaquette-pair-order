/-
FH.HX_A1b: the trees of FH.HX_A1a represent vectors of the fermionic Fock spaces of FH.I_Model for one and two plaquettes, and the
tree operations are the operators `cOp` and their adjoints.
-/
import FH.HX_A1a

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section G
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
/-- change one occupation -/
def st (s : S → Loc) (x : S) (m : LMode) (b : Bool) : S → Loc := Function.update s x (Function.update (s x) m b)
/-- the sign of `c_{x,m}` -/
def sig (o : S → ℕ) (s : S → Loc) (x : S) (m : LMode) : ℂ := (∏ y, if o y < o x then sgn (nocc (s y)) else 1) *
        sgn (Finset.univ.filter (fun m' => mord m' < mord m ∧ s x m' = true)).card
lemma sig_st (s : S → Loc) (x : S) (m : LMode) (b : Bool) : sig o (st s x m b) x m = sig o s x m := by
  unfold sig; congr 1
  · refine Finset.prod_congr rfl fun y _ => ?_
    by_cases h : o y < o x
    · have : y ≠ x := by rintro rfl; exact lt_irrefl _ h
      rw [if_pos h, if_pos h]; simp [st, this]
    · rw [if_neg h, if_neg h]
  · congr 2; ext m'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun h => ?_
    have : m' ≠ m := by rintro rfl; exact lt_irrefl _ h
    simp [st, this]
lemma st_self (s : S → Loc) (x : S) (m : LMode) (b : Bool) : st s x m b x m = b := by simp [st]
lemma st_st (s : S → Loc) (x : S) (m : LMode) (b c : Bool) : st (st s x m b) x m c = st s x m c := by simp [st]
lemma st_eq (s : S → Loc) (x : S) (m : LMode) {b : Bool} (h : s x m = b) : st s x m b = s := by subst h; simp [st]
lemma sig_conj (s : S → Loc) (x : S) (m : LMode) : (starRingEnd ℂ) (sig o s x m) = sig o s x m := by
  unfold sig sgn; rw [map_mul, map_prod, map_pow]
  congr 1
  · refine Finset.prod_congr rfl fun y _ => ?_; split_ifs <;> simp
  · simp
lemma cOp_sig (x : S) (m : LMode) (s s' : S → Loc) : cOp o x m s s' = if s' x m = true ∧ s = st s' x m false then sig o s x m else 0 := by
  rw [cOp_entry]; change (if s' x m = true ∧ s = st s' x m false then _ else _) = _
  by_cases h : s' x m = true ∧ s = st s' x m false
  · rw [if_pos h, if_pos h]; unfold sig; congr 3; ext m'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine and_congr_right fun h' => ?_
    have : m' ≠ m := by rintro rfl; exact lt_irrefl _ h'
    rw [h.2]; simp [st, this]
  · rw [if_neg h, if_neg h]
lemma act_c (x : S) (m : LMode) (v : Vec (S → Loc)) (s : S → Loc) : act (cOp o x m) v s = if s x m then 0 else sig o s x m * v (st s x m true) := by
  rw [act_apply]
  by_cases h : s x m = true
  · rw [if_pos h]; refine Finset.sum_eq_zero fun s' _ => ?_
    rw [cOp_sig, if_neg, zero_mul]; rintro ⟨-, h2⟩; rw [h2, st_self] at h; exact absurd h (by simp)
  · rw [if_neg h, Finset.sum_eq_single (st s x m true)]
    · rw [cOp_sig, if_pos]; exact ⟨st_self _ _ _ _, by rw [st_st, st_eq _ _ _ (by simpa using h)]⟩
    · intro s' _ hs; rw [cOp_sig, if_neg, zero_mul]; rintro ⟨h1, h2⟩; exact hs (by rw [h2, st_st, st_eq _ _ _ h1])
    · intro h; exact absurd (Finset.mem_univ _) h
lemma act_cd (x : S) (m : LMode) (v : Vec (S → Loc)) (s : S → Loc) : act (cOp o x m)ᴴ v s = if s x m then sig o s x m * v (st s x m false) else 0 := by
  rw [act_apply]
  have e : ∀ s', (cOp o x m)ᴴ s s' = if s x m = true ∧ s' = st s x m false then sig o s' x m else 0 := fun s' => by
    rw [conjTranspose_apply, cOp_sig]; split_ifs
    · exact sig_conj _ _ _
    · simp
  by_cases h : s x m = true
  · rw [if_pos h, Finset.sum_eq_single (st s x m false)]
    · rw [e, if_pos ⟨h, rfl⟩, sig_st]
    · intro s' _ hs; rw [e, if_neg, zero_mul]; exact fun a => hs a.2
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]; exact Finset.sum_eq_zero fun s' _ => by rw [e, if_neg (fun a => h a.1), zero_mul]

/-- `β` lists the occupations in Jordan-Wigner order -/
structure BM (o : S → ℕ) (β : (S → Loc) → ℕ → Bool) (dc : ℕ → S × LMode) (N : ℕ) : Prop where
  h1 : ∀ s k, k < N → β s k = s (dc k).1 (dc k).2
  h2 : ∀ s k b, k < N → β (st s (dc k).1 (dc k).2 b) = T.up (β s) k b
  h3 : ∀ s k, k < N → ((T.pre k (β s) : ℤ) : ℂ) = sig o s (dc k).1 (dc k).2
/-- the vector of a tree -/
def tv1 (β : (S → Loc) → ℕ → Bool) (t : T) : Vec (S → Loc) := WithLp.toLp 2 fun s => ((T.ev t (β s) : ℤ) : ℂ)
namespace OE
/-- the operator of an expression -/
def den (o : S → ℕ) (dc : ℕ → S × LMode) (e : OE) : Matrix (S → Loc) (S → Loc) ℂ :=
  OE.rec (fun k => cOp o (dc k).1 (dc k).2) (fun k => (cOp o (dc k).1 (dc k).2)ᴴ) (fun _ _ a b => a + b) (fun _ _ a b => a * b) (fun z _ a => (z:ℂ) • a) e
def ok (N : ℕ) (e : OE) : Prop := OE.rec (fun k => k < N) (fun k => k < N) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) (fun _ _ a => a) e
end OE
variable {β : (S → Loc) → ℕ → Bool} {dc : ℕ → S × LMode} {N : ℕ}
lemma tv1_ad (t u : T) : tv1 β (T.ad t u) = tv1 β t + tv1 β u := by ext s; show ((T.ev _ _ : ℤ) : ℂ) = _ + _; rw [T.ev_ad]; push_cast; rfl
lemma tv1_sm (z : ℤ) (t : T) : tv1 β (T.sm z t) = (z:ℂ) • tv1 β t := by ext s; show ((T.ev _ _ : ℤ) : ℂ) = _ * _; rw [T.ev_sm]; push_cast; rfl
theorem act_den (hb : BM o β dc N) (e : OE) (he : e.ok N) (t : T) : act (e.den o dc) (tv1 β t) = tv1 β (e.run t) := by
  induction e generalizing t with
  | an k =>
    ext s; show act (cOp o _ _) _ s = ((T.ev (T.an k false t) (β s) : ℤ) : ℂ)
    have he' : k < N := he
    rw [act_c, T.ev_an, hb.h1 s k he']; split_ifs
    · simp
    · show _ * ((T.ev t (β _) : ℤ) : ℂ) = _; rw [hb.h2 s k _ he', ← hb.h3 s k he']; simp [T.sb]
  | cr k =>
    ext s; show act (cOp o _ _)ᴴ _ s = ((T.ev (T.cr k false t) (β s) : ℤ) : ℂ)
    have he' : k < N := he
    rw [act_cd, T.ev_cr, hb.h1 s k he']; split_ifs
    · show _ * ((T.ev t (β _) : ℤ) : ℂ) = _; rw [hb.h2 s k _ he', ← hb.h3 s k he']; simp [T.sb]
    · simp
  | ad a b ia ib => show act (a.den o dc + b.den o dc) _ = tv1 β (T.ad (a.run t) (b.run t)); rw [act_add, tv1_ad, ia he.1, ib he.2]
  | ml a b ia ib => show act (a.den o dc * b.den o dc) _ = tv1 β (a.run (b.run t)); rw [act_mul, ib he.2, ia he.1]
  | sm z a ia => show act ((z:ℂ) • a.den o dc) _ = tv1 β (T.sm z (a.run t)); rw [act_smul, tv1_sm, ia he]
end G

/-! ## The bit orders -/
def md (k : ℕ) : LMode := (((k % 8 / 2 : ℕ) : ZMod 4), k % 2 == 0)
lemma md_mord (k : ℕ) (h : k < 8) : mord (md k) = k := by
  interval_cases k <;> decide
lemma md_inj (m : LMode) (k : ℕ) (h : k < 8) : m = md k ↔ mord m = k := by
  constructor
  · rintro rfl; exact md_mord k h
  · intro e; revert m; interval_cases k <;> decide
lemma sgn_card (f : Loc) (N : ℕ) (h : N ≤ 8) : sgn (Finset.univ.filter (fun m' => mord m' < N ∧ f m' = true)).card = ((T.pre N (fun i => f (md i)) : ℤ) : ℂ) := by
  have pr : ∀ (N : ℕ) (g : ℕ → Bool), T.pre N g = ∏ i ∈ Finset.range N, T.sb (g i) := by
    intro N; induction N with
    | zero => intro g; rfl
    | succ N ih => intro g; show T.sb (g 0) * T.pre N _ = _; rw [ih, Finset.prod_range_succ']; ring
  rw [pr]; unfold sgn
  have e : (Finset.univ.filter (fun m' => mord m' < N ∧ f m' = true)) = ((Finset.range N).filter fun i => f (md i) = true).image md := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, b⟩; have := (md_inj m (mord m) (by omega)).mpr rfl; exact ⟨mord m, ⟨a, by rwa [← this]⟩, this.symm⟩
    · rintro ⟨i, ⟨a, b⟩, rfl⟩; rw [md_mord i (by omega)]; exact ⟨a, b⟩
  rw [e, Finset.card_image_of_injOn]
  · rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]; push_cast; refine Finset.prod_congr rfl fun i _ => ?_
    unfold T.sb; split_ifs <;> simp
  · intro i hi j hj e; simp at hi hj
    have := md_mord i (by omega); rw [show md i = md j from e, md_mord j (by omega)] at this; exact this.symm
lemma sgn_nocc (f : Loc) : sgn (nocc f) = ((T.pre 8 (fun i => f (md i)) : ℤ) : ℂ) := by
  rw [← sgn_card f 8 le_rfl]; unfold nocc; congr 2; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨(by decide : ∀ m : LMode, mord m < 8) m, h⟩, fun h => h.2⟩
lemma pre_congr (N : ℕ) {f g : ℕ → Bool} (h : ∀ i < N, f i = g i) : T.pre N f = T.pre N g := by
  induction N generalizing f g with
  | zero => rfl
  | succ N ih => show T.sb (f 0) * T.pre N _ = T.sb (g 0) * T.pre N _; rw [h 0 (by omega), ih fun i hi => h (i+1) (by omega)]
lemma pre_add (M N : ℕ) (f : ℕ → Bool) : T.pre (M + N) f = T.pre M f * T.pre N (fun i => f (i + M)) := by
  induction M generalizing f with
  | zero => show _ = 1 * _; rw [one_mul, zero_add]; rfl
  | succ M ih =>
    rw [show M + 1 + N = (M + N) + 1 by omega]
    show T.sb (f 0) * T.pre (M+N) _ = T.sb (f 0) * T.pre M _ * _; rw [ih, mul_assoc]; rfl

/-- occupations of one plaquette, followed by `g` -/
def β1 (g : ℕ → Bool) (s : Unit → Loc) : ℕ → Bool := fun i => if i < 8 then s () (md i) else g (i - 8)
def dc1 (k : ℕ) : Unit × LMode := ((), md k)
lemma β1_BM (g) : BM o1 (β1 g) dc1 8 where
  h1 s k h := by simp [β1, dc1, h]
  h2 s k b h := by
    funext i; unfold β1 T.up; beta_reduce
    by_cases hi : i < 8
    · rw [if_pos hi]; by_cases e : i = k
      · subst e; rw [if_pos rfl]; simp [st, dc1]
      · rw [if_neg e, if_pos hi]
        have : md i ≠ md k := fun a => e (by have := md_mord i hi; rw [a, md_mord k h] at this; exact this.symm)
        simp [st, dc1, this]
    · rw [if_neg hi, if_neg (by omega), if_neg hi]
  h3 s k h := by
    unfold sig; rw [show (∏ y, if o1 y < o1 (dc1 k).1 then sgn (nocc (s y)) else 1) = 1 by simp [o1], one_mul]
    show _ = sgn (Finset.univ.filter (fun m' => mord m' < mord (md k) ∧ s () m' = true)).card
    rw [md_mord k h, sgn_card _ k (by omega), pre_congr k fun i hi => ?_]
    unfold β1; rw [if_pos (by omega)]
/-- occupations of two plaquettes -/
def β2 (s : Bool → Loc) : ℕ → Bool := fun i => if i < 16 then s (decide (8 ≤ i)) (md i) else false
def dc2 (k : ℕ) : Bool × LMode := (decide (8 ≤ k), md k)
lemma md_add (i : ℕ) : md (i + 8) = md i := by unfold md; rw [Nat.add_mod_right, show (i + 8) % 2 = i % 2 by omega]
lemma md_inj' {i k : ℕ} (hi : i < 16) (hk : k < 16) (h1 : decide (8 ≤ i) = decide (8 ≤ k)) (h2 : md i = md k) : i = k := by
  rw [decide_eq_decide] at h1
  by_cases h : 8 ≤ k
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (h1.mpr h)
    rw [md_add, md_add] at h2; have := md_mord a (by omega); rw [← h2, md_mord b (by omega)] at this; omega
  · have := md_mord k (by omega); rw [← h2, md_mord i (by omega)] at this; exact this
lemma β2_BM : BM Local.o2 β2 dc2 16 where
  h1 s k h := by simp [β2, dc2, h]
  h2 s k b h := by
    funext i; unfold β2 T.up; beta_reduce
    by_cases hi : i < 16
    · rw [if_pos hi, if_pos hi]; by_cases e : i = k
      · subst e; rw [if_pos rfl]; simp [st, dc2]
      · rw [if_neg e]; unfold st dc2; simp only
        by_cases e1 : decide (8 ≤ i) = decide (8 ≤ k)
        · have : md i ≠ md k := fun a => e (md_inj' hi h e1 a)
          rw [e1]; simp [this]
        · rw [Function.update_of_ne e1]
    · rw [if_neg hi, if_neg hi, if_neg (by omega)]
  h3 s k h := by
    unfold sig; rw [Fintype.prod_bool]
    show _ = _ * sgn (Finset.univ.filter (fun m' => mord m' < mord (md k) ∧ s (decide (8 ≤ k)) m' = true)).card
    by_cases h8 : 8 ≤ k
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h8
      rw [md_add, md_mord a (by omega), sgn_card _ a (by omega), show dc2 (a+8) = (true, md (a+8)) by simp [dc2]]
      simp only [h8, decide_true]
      rw [add_comm a 8, pre_add, if_neg (show ¬ Local.o2 true < Local.o2 true by decide), if_pos (show Local.o2 false < Local.o2 true by decide), one_mul, sgn_nocc]
      rw [pre_congr 8 (g := fun i => s false (md i)) fun i hi => ?_, pre_congr a (g := fun i => s true (md i)) fun i hi => ?_]
      · push_cast; rfl
      · unfold β2; rw [if_pos (by omega), md_add]; simp
      · unfold β2; rw [if_pos (by omega)]; simp [show ¬ 8 ≤ i by omega]
    · rw [md_mord k (by omega), sgn_card _ k (by omega), show dc2 k = (false, md k) by simp [dc2, h8]]
      simp only [h8, decide_false]; rw [if_neg (show ¬ Local.o2 true < Local.o2 false by decide), if_neg (show ¬ Local.o2 false < Local.o2 false by decide), one_mul, one_mul]
      rw [pre_congr k (g := fun i => s false (md i)) fun i hi => ?_]
      unfold β2; rw [if_pos (by omega)]; simp [show ¬ 8 ≤ i by omega]
end FH.HX
#print axioms FH.HX.act_den
#print axioms FH.HX.β2_BM
#print axioms FH.HX.β1_BM
