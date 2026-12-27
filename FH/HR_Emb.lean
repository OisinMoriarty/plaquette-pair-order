/-
FH.HR_Emb (second encoding of Parts H, I): one-site operators and automorphisms.
`R k O A`: the local matrix `O` (parity `k`) is a polynomial in the local annihilators and `A x` is the same polynomial in
`cOp o x m`.  Every even `O` occurs, and then `A x = emb x O`.  Hence a unitary that maps `c_{x,m}` to `c_{gx,m}` maps
`emb x O` to `emb (g x) O` for every even `O` (`cov_emb`).
-/
import FH.HR_Cons
import Mathlib.Data.Matrix.Basis

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

variable {S : Type} [Fintype S] [DecidableEq S]
section E
variable {V : Type*} [Fintype V] [DecidableEq V]
lemma prodEmb_mul (A B : S → Matrix V V ℂ) : prodEmb A * prodEmb B = prodEmb fun x => A x * B x := by
  ext s s'
  simp only [mul_apply, prodEmb, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
lemma prodEmb_one : prodEmb (fun _ : S => (1 : Matrix V V ℂ)) = 1 := by
  ext s s'
  unfold prodEmb
  by_cases h : s = s'
  · subst h; simp
  · rw [one_apply_ne h]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (one_apply_ne hx)
lemma prodEmb_star (A : S → Matrix V V ℂ) : (prodEmb A)ᴴ = prodEmb fun x => (A x)ᴴ := by
  ext s s'; simp [prodEmb, conjTranspose_apply]
lemma emb_entry (x : S) (O : Matrix V V ℂ) (s s' : S → V) :
    emb x O s s' = if ∀ y, y ≠ x → s y = s' y then O (s x) (s' x) else 0 := by
  unfold emb prodEmb
  split_ifs with h
  · rw [Finset.prod_eq_single x]
    · show (if x = x then O else 1) _ _ = _; rw [if_pos rfl]
    · intro y _ hy; show (if y = x then O else 1) _ _ = _; rw [if_neg hy, h y hy, one_apply_eq]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · push_neg at h; obtain ⟨y, hy, hne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    show (if y = x then O else 1) _ _ = _; rw [if_neg hy, one_apply_ne hne]
lemma emb_mul (x : S) (A B : Matrix V V ℂ) : emb x A * emb x B = emb x (A * B) := by
  unfold emb; rw [prodEmb_mul]; congr 1; funext y; split_ifs <;> simp
lemma emb_one (x : S) : emb x (1 : Matrix V V ℂ) = 1 := by
  unfold emb; rw [← prodEmb_one]; congr 1; funext y; split_ifs <;> rfl
lemma emb_star (x : S) (A : Matrix V V ℂ) : (emb x A)ᴴ = emb x Aᴴ := by
  unfold emb; rw [prodEmb_star]; congr 1; funext y; split_ifs <;> simp
lemma emb_add (x : S) (A B : Matrix V V ℂ) : emb x (A + B) = emb x A + emb x B := by
  ext s s'; rw [Matrix.add_apply, emb_entry, emb_entry, emb_entry]; split_ifs <;> simp
lemma emb_smul (x : S) (c : ℂ) (A : Matrix V V ℂ) : emb x (c • A) = c • emb x A := by
  ext s s'; rw [Matrix.smul_apply, emb_entry, emb_entry]; split_ifs <;> simp
lemma emb_comm {x y : S} (h : x ≠ y) (A B : Matrix V V ℂ) : emb x A * emb y B = emb y B * emb x A := by
  unfold emb; rw [prodEmb_mul, prodEmb_mul]; congr 1; funext z
  by_cases hx : z = x
  · subst hx; rw [if_pos rfl, if_neg h]; simp
  · rw [if_neg hx]; simp
end E

lemma single_app {n : Type*} [DecidableEq n] (i j a b : n) : (single i j (1:ℂ)) a b = if i = a ∧ j = b then 1 else 0 := rfl

/-! ## strings -/
variable (o : S → ℕ)
/-- the string in front of the modes of `x` -/
def JW (x : S) : Matrix (S → Loc) (S → Loc) ℂ := diagonal fun s => ∏ y, if o y < o x then sgn (nocc (s y)) else 1
lemma sgn_sq (k : ℕ) : sgn k * sgn k = 1 := by unfold sgn; rw [← mul_pow]; simp
lemma JW_sq (x : S) : JW o x * JW o x = 1 := by
  unfold JW; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext s
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun y _ => ?_
  split_ifs
  · exact sgn_sq _
  · simp
lemma JW_star (x : S) : (JW o x)ᴴ = JW o x := by
  unfold JW; rw [diagonal_conjTranspose]; congr 1; funext s
  rw [Pi.star_apply, star_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  split_ifs <;> simp [sgn]
lemma JW_comm (x : S) (O : Matrix Loc Loc ℂ) : JW o x * emb x O = emb x O * JW o x := by
  ext s s'
  unfold JW; rw [diagonal_mul, mul_diagonal, emb_entry]
  split_ifs with h
  · rw [mul_comm]; congr 1
    refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [h y (by rintro rfl; exact lt_irrefl _ hy)]
    · rfl
  · simp

/-- `JW^k` for a parity -/
def JP (k : Bool) (x : S) : Matrix (S → Loc) (S → Loc) ℂ := if k then JW o x else 1
lemma JP_mul (k l : Bool) (x : S) : JP o k x * JP o l x = JP o (xor k l) x := by
  unfold JP; cases k <;> cases l <;> simp [JW_sq]
lemma JP_comm (k : Bool) (x : S) (O : Matrix Loc Loc ℂ) : JP o k x * emb x O = emb x O * JP o k x := by
  unfold JP; cases k <;> simp [JW_comm]
lemma JP_star (k : Bool) (x : S) : (JP o k x)ᴴ = JP o k x := by unfold JP; cases k <;> simp [JW_star]

inductive R : Bool → Matrix Loc Loc ℂ → (S → Matrix (S → Loc) (S → Loc) ℂ) → Prop
  | one : R false 1 fun _ => 1
  | c (m) : R true (cLoc m) fun x => cOp o x m
  | star {k O A} : R k O A → R k Oᴴ fun x => (A x)ᴴ
  | mul {k l O O' A A'} : R k O A → R l O' A' → R (xor k l) (O * O') fun x => A x * A' x
  | add {k O O' A A'} : R k O A → R k O' A' → R k (O + O') fun x => A x + A' x
  | smul {k O A} (z : ℂ) : R k O A → R k (z • O) fun x => z • A x
variable {o}
lemma R.val {k : Bool} {O : Matrix Loc Loc ℂ} {A : S → Matrix (S → Loc) (S → Loc) ℂ} (h : R o k O A) (x : S) : A x = JP o k x * emb x O := by
  induction h with
  | one => simp [JP, emb_one]
  | c m => rfl
  | star _ ih => show (_)ᴴ = _; rw [ih, conjTranspose_mul, JP_star, emb_star, JP_comm]
  | @mul k l O O' A A' _ _ i1 i2 =>
    show A x * A' x = _
    rw [i1, i2, ← JP_mul, ← emb_mul]
    calc _ = JP o k x * (emb x O * JP o l x) * emb x O' := by simp only [mul_assoc]
      _ = _ := by rw [← JP_comm]; simp only [mul_assoc]
  | add _ _ i1 i2 => show _ + _ = _; rw [i1, i2, emb_add, mul_add]
  | smul z _ ih => show z • _ = _; rw [ih, emb_smul, mul_smul_comm]

/-! ### every matrix unit is a polynomial -/
variable (o) in
/-- `O` has parity `k` and is a polynomial -/
def Po (k : Bool) (O : Matrix Loc Loc ℂ) : Prop := ∃ A, R o k O A
lemma cLoc_entry (m : LMode) (s s' : Loc) : cLoc m s s' = if s' m = true ∧ s = Function.update s' m false then
    sgn (Finset.univ.filter (fun m' => mord m' < mord m ∧ s' m' = true)).card else 0 := rfl
lemma upd_back {s : Loc} {m : LMode} (h : s m = false) : s = Function.update (Function.update s m true) m false := by
  funext i; by_cases hi : i = m
  · subst hi; simp [h]
  · simp [hi]
lemma num_loc (m : LMode) : cLoc m * (cLoc m)ᴴ = diagonal fun s => if s m = false then 1 else 0 := by
  ext s s'
  rw [mul_apply]
  by_cases h : s = s' ∧ s m = false
  · obtain ⟨rfl, h⟩ := h
    rw [diagonal_apply_eq, if_pos h, Finset.sum_eq_single (Function.update s m true)]
    · rw [conjTranspose_apply, cLoc_entry, if_pos ⟨by simp, upd_back h⟩]
      have : ∀ k, sgn k * star (sgn k) = 1 := fun k => by
        have : star (sgn k) = sgn k := by simp [sgn]
        rw [this, sgn_sq]
      exact this _
    · intro t _ ht; rw [cLoc_entry, if_neg, zero_mul]
      rintro ⟨h1, h2⟩; apply ht; rw [h2]; funext i; by_cases hi : i = m
      · subst hi; simp [h1]
      · simp [hi]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_zero]
    · by_cases e : s = s'
      · subst e; rw [diagonal_apply_eq, if_neg (fun a => h ⟨rfl, a⟩)]
      · rw [diagonal_apply_ne _ e]
    · intro t _; rw [conjTranspose_apply, cLoc_entry, cLoc_entry]
      by_cases h1 : t m = true ∧ s = Function.update t m false
      · rw [if_neg (c := t m = true ∧ s' = Function.update t m false)]; · simp
        rintro ⟨-, h2⟩; apply h; refine ⟨by rw [h1.2, h2], by rw [h1.2]; simp⟩
      · rw [if_neg h1, zero_mul]
lemma Po.of {k k' : Bool} {O O' : Matrix Loc Loc ℂ} (h : Po o k O) (hk : k = k') (hO : O = O') : Po o k' O' := by subst hk hO; exact h
lemma Po_vac (M : Finset LMode) : Po o false (diagonal fun s : Loc => if ∀ m ∈ M, s m = false then (1:ℂ) else 0) := by
  induction M using Finset.induction_on with
  | empty => exact Po.of ⟨_, R.one⟩ rfl (by simp)
  | insert m M hm ih =>
    obtain ⟨A, hA⟩ := ih
    have := ((R.c (o := o) m).mul (R.c m).star).mul hA
    rw [num_loc, diagonal_mul_diagonal] at this
    refine Po.of ⟨_, this⟩ rfl ?_
    congr 1; funext s; by_cases h : s m = false <;> simp [h]
def indi (T : Finset LMode) : Loc := fun m => decide (m ∈ T)
def par (n : ℕ) : Bool := decide (n % 2 = 1)
lemma Po_ket (T : Finset LMode) : Po o (par T.card) (single (indi T) (indi ∅) 1) := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := Po_vac (o := o) Finset.univ
    refine Po.of ⟨A, hA⟩ (by simp [par]) ?_
    symm; ext a b; rw [single_app, diagonal_apply]
    have e : ∀ a : Loc, (indi ∅ = a) ↔ ∀ m ∈ Finset.univ, a m = false := by
      intro a; constructor
      · rintro rfl; simp [indi]
      · intro h; funext m; simp [indi, h m]
    by_cases hab : a = b
    · subst hab; simp only [e, and_self, if_true]
    · rw [if_neg hab, if_neg]; rintro ⟨rfl, rfl⟩; exact hab rfl
  | insert m T hm ih =>
    obtain ⟨A, hA⟩ := ih
    set z : ℂ := sgn (Finset.univ.filter (fun m' => mord m' < mord m ∧ indi (insert m T) m' = true)).card
    have h1 := ((R.c (o := o) m).star.mul hA).smul z
    have hz : z * star z = 1 := by
      have : star z = z := by simp [z, sgn]
      rw [this]; exact sgn_sq _
    have key : z • ((cLoc m)ᴴ * single (indi T) (indi ∅) (1:ℂ)) = single (indi (insert m T)) (indi ∅) 1 := by
      ext a b
      rw [Matrix.smul_apply, smul_eq_mul]
      by_cases hb : indi ∅ = b
      · subst hb
        rw [mul_single_apply_same, conjTranspose_apply, mul_one, cLoc_entry, single_app]
        have e : (a m = true ∧ indi T = Function.update a m false) ↔ (indi (insert m T) = a) := by
          constructor
          · rintro ⟨h1, h2⟩; funext i
            by_cases hi : i = m
            · subst hi; simp [indi, h1]
            · have := congrFun h2 i; simp [indi, hi] at this ⊢; exact this
          · rintro rfl; refine ⟨by simp [indi], ?_⟩
            funext i; by_cases hi : i = m
            · subst hi; simp [indi, hm]
            · simp [indi, hi]
        by_cases ha : indi (insert m T) = a
        · rw [if_pos (e.mpr ha), if_pos ⟨ha, rfl⟩, ← ha]; exact hz
        · rw [if_neg (fun h => ha (e.mp h)), if_neg (fun h => ha h.1)]; simp
      · rw [mul_single_apply_of_ne _ _ _ _ _ (fun h => hb h.symm), single_app, if_neg (fun h => hb h.2), mul_zero]
    rw [key] at h1
    refine Po.of ⟨_, h1⟩ ?_ rfl
    · rw [Finset.card_insert_of_notMem hm]; unfold par
      rcases Nat.mod_two_eq_zero_or_one T.card with h | h
      · have : (T.card + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (T.card + 1) % 2 = 0 := by omega
        simp [h, this]
lemma indi_supp (s : Loc) : indi (Finset.univ.filter fun m => s m = true) = s := by funext m; simp [indi]
lemma Po_unit (s s' : Loc) (h : nocc s % 2 = nocc s' % 2) : Po o false (single s s' 1) := by
  obtain ⟨A, hA⟩ := Po_ket (o := o) (Finset.univ.filter fun m => s m = true)
  obtain ⟨B, hB⟩ := Po_ket (o := o) (Finset.univ.filter fun m => s' m = true)
  rw [indi_supp] at hA hB
  have := hA.mul hB.star
  rw [conjTranspose_single, single_mul_single_same, star_one, mul_one] at this
  refine Po.of ⟨_, this⟩ ?_ rfl
  show xor (par (nocc s)) (par (nocc s')) = _; unfold par; rw [h]; simp

/-- even local matrix -/
def EvL (O : Matrix Loc Loc ℂ) : Prop := ∀ s s', O s s' ≠ 0 → nocc s % 2 = nocc s' % 2
lemma Po_even {O : Matrix Loc Loc ℂ} (h : EvL O) : Po o false O := by
  have sum : ∀ (ι : Type) (s : Finset ι) (F : ι → Matrix Loc Loc ℂ), (∀ i ∈ s, Po o false (F i)) → Po o false (∑ i ∈ s, F i) := by
    classical
    intro ι s F
    induction s using Finset.induction_on with
    | empty => intro _; obtain ⟨A, hA⟩ : Po o false ((0:ℂ) • (1 : Matrix Loc Loc ℂ)) := ⟨_, R.one.smul 0⟩
               rw [zero_smul] at hA; exact ⟨A, by simpa using hA⟩
    | insert a s ha ih =>
      intro H
      obtain ⟨A, hA⟩ := H a (Finset.mem_insert_self _ _)
      obtain ⟨B, hB⟩ := ih fun i hi => H i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha]; exact ⟨_, hA.add hB⟩
  rw [matrix_eq_sum_single O]
  refine sum _ _ _ fun s _ => sum _ _ _ fun s' _ => ?_
  by_cases hz : O s s' = 0
  · obtain ⟨A, hA⟩ : Po o false ((0:ℂ) • (1 : Matrix Loc Loc ℂ)) := ⟨_, R.one.smul 0⟩
    rw [zero_smul] at hA; rw [hz, single_zero]; exact ⟨A, hA⟩
  · obtain ⟨A, hA⟩ := Po_unit (o := o) s s' (h s s' hz)
    have := hA.smul (O s s'); rw [smul_single, smul_eq_mul, mul_one] at this; exact ⟨_, this⟩

/-! ## automorphisms -/
/-- `U` is unitary and maps `c_{x,m}` to `c_{gx,m}` -/
structure Im (o : S → ℕ) (g : S → S) (U : Matrix (S → Loc) (S → Loc) ℂ) : Prop where
  u1 : U * Uᴴ = 1
  u2 : Uᴴ * U = 1
  c : ∀ x m, U * cOp o x m * Uᴴ = cOp o (g x) m
/-- conjugation -/
def cj {n : Type*} [Fintype n] (U A : Matrix n n ℂ) : Matrix n n ℂ := U * A * Uᴴ
section cj
variable {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
include h2 in
lemma cj_mul (A B : Matrix n n ℂ) : cj U (A * B) = cj U A * cj U B := by
  unfold cj
  calc _ = U * A * 1 * B * Uᴴ := by simp only [mul_assoc, one_mul]
    _ = _ := by rw [← h2]; simp only [mul_assoc]
lemma cj_add (A B : Matrix n n ℂ) : cj U (A + B) = cj U A + cj U B := by unfold cj; rw [mul_add, add_mul]
lemma cj_sub (A B : Matrix n n ℂ) : cj U (A - B) = cj U A - cj U B := by unfold cj; rw [mul_sub, sub_mul]
lemma cj_neg (A : Matrix n n ℂ) : cj U (-A) = -cj U A := by unfold cj; rw [mul_neg, neg_mul]
lemma cj_smul (c : ℂ) (A : Matrix n n ℂ) : cj U (c • A) = c • cj U A := by unfold cj; rw [mul_smul_comm, smul_mul_assoc]
lemma cj_star (A : Matrix n n ℂ) : cj U Aᴴ = (cj U A)ᴴ := by
  unfold cj; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
include h1 in
lemma cj_one : cj U (1 : Matrix n n ℂ) = 1 := by unfold cj; rw [mul_one, h1]
lemma cj_zero : cj U (0 : Matrix n n ℂ) = 0 := by unfold cj; rw [mul_zero, zero_mul]
lemma cj_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) : cj U (∑ i ∈ s, A i) = ∑ i ∈ s, cj U (A i) := by
  unfold cj; rw [Finset.mul_sum, Finset.sum_mul]
include h1 h2 in
/-- the functional calculus is covariant -/
theorem cj_fcal (A : Matrix n n ℂ) (f : ℝ → ℂ) : cj U (fcal A f) = fcal (cj U A) f := by
  by_cases hA : Herm A
  · have hB : Herm (cj U A) := by unfold Herm; rw [← cj_star, hA]
    set W := U * eU A hA with hW
    have key : fcal (cj U A) f * W = W * diagonal fun i => f (eE A hA i) := by
      have e0 : cj U A * W = W * diagonal fun i => (eE A hA i : ℂ) := by
        have := eU_spec A hA
        calc _ = U * (A * ((Uᴴ * U) * eU A hA)) := by unfold cj; rw [hW]; simp only [mul_assoc]
          _ = U * ((eU A hA * diagonal (fun i => (eE A hA i : ℂ)) * (eU A hA)ᴴ) * eU A hA) := by rw [h2, one_mul, ← this]
          _ = _ := by rw [mul_assoc (eU A hA * _), eU_mul', mul_one, hW]; simp only [mul_assoc]
      ext i j
      have e1 := fcal_eig hB f (W * diagonal (Pi.single j 1)) (eE A hA j) (by
        rw [← mul_assoc, e0]; ext a b
        rw [mul_diagonal, mul_diagonal, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
        by_cases hb : b = j
        · subst hb; simp; ring
        · simp [Pi.single_eq_of_ne hb])
      have := congrFun (congrFun e1 i) j
      rw [← mul_assoc, mul_diagonal, Matrix.smul_apply, mul_diagonal] at this
      simp only [Pi.single_eq_same, mul_one, smul_eq_mul] at this
      rw [this, mul_diagonal, mul_comm]
    have hWW : W * Wᴴ = 1 := by
      rw [hW, conjTranspose_mul]
      calc _ = U * (eU A hA * (eU A hA)ᴴ) * Uᴴ := by simp only [mul_assoc]
        _ = 1 := by rw [eU_mul, mul_one, h1]
    calc _ = W * diagonal (fun i => f (eE A hA i)) * Wᴴ := by
          rw [fcal_def hA, hW, conjTranspose_mul]; unfold cj; simp only [mul_assoc]
      _ = fcal (cj U A) f := by rw [← key, mul_assoc, hWW, mul_one]
  · have hB : ¬ Herm (cj U A) := by
      intro h; apply hA; unfold Herm at h ⊢; rw [← cj_star] at h
      have := congrArg (fun X => Uᴴ * X * U) h
      have e : ∀ X, Uᴴ * cj U X * U = X := by
        intro X; unfold cj
        calc _ = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [mul_assoc]
          _ = X := by rw [h2, one_mul, mul_one]
      simpa only [e] using this
    unfold fcal; rw [dif_neg hA, dif_neg hB, cj_zero]
end cj

variable {g : S → S} {U : Matrix (S → Loc) (S → Loc) ℂ}
lemma R.cov {k : Bool} {O : Matrix Loc Loc ℂ} {A : S → Matrix (S → Loc) (S → Loc) ℂ} (hU : Im o g U) (h : R o k O A) (x : S) :
    cj U (A x) = A (g x) := by
  induction h with
  | one => exact cj_one hU.u1
  | c m => exact hU.c x m
  | star _ ih => rw [cj_star, ih]
  | mul _ _ i1 i2 => rw [cj_mul hU.u2, i1, i2]
  | add _ _ i1 i2 => rw [cj_add, i1, i2]
  | smul z _ ih => rw [cj_smul, ih]
/-- one-site even operators move with the site -/
theorem cov_emb (hU : Im o g U) {O : Matrix Loc Loc ℂ} (hO : EvL O) (x : S) : cj U (emb x O) = emb (g x) O := by
  obtain ⟨A, hA⟩ := Po_even (o := o) hO
  have h := fun y => hA.val y
  simp only [JP, Bool.false_eq_true, if_false, one_mul] at h
  rw [← h, ← h, hA.cov hU]
#print axioms cj_fcal
#print axioms cov_emb
end FH.HR
