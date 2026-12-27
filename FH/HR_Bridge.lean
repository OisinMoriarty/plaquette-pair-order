/-
FH.HR_Bridge (second encoding of Parts H, I): the Fock model of FH.I_Model and the one of FH.A_Fock / FH.A_Model are the
same.  `cfg` identifies `Finset (S × I1)` with `S → Loc`; under it `cOp` is `ann`.  Hence the CAR for `cOp`.
-/
import FH.I_App
import FH.A_Model

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HR
open FH.HI

variable {S : Type} [Fintype S] [DecidableEq S]

/-- occupation pattern of a set of modes -/
def cfg : Finset (S × LMode) ≃ (S → Loc) where
  toFun T := fun x m => decide ((x, m) ∈ T)
  invFun s := Finset.univ.filter fun p => s p.1 p.2 = true
  left_inv T := by ext p; simp
  right_inv s := by funext x m; simp

lemma cfg_apply (T : Finset (S × LMode)) (x : S) (m : LMode) : cfg T x m = decide ((x, m) ∈ T) := rfl

/-- remove the electron `(x,m)` -/
def rem (s : S → Loc) (x : S) (m : LMode) : S → Loc := Function.update s x (Function.update (s x) m false)

lemma cOp_entry (o : S → ℕ) (x : S) (m : LMode) (s s' : S → Loc) :
    cOp o x m s s' = if s' x m = true ∧ s = rem s' x m then
      (∏ y, if o y < o x then sgn (nocc (s y)) else 1) *
        sgn (Finset.univ.filter (fun m' => mord m' < mord m ∧ s' x m' = true)).card else 0 := by
  unfold cOp
  rw [diagonal_mul]
  unfold emb prodEmb
  by_cases h : s' x m = true ∧ s = rem s' x m
  · rw [if_pos h]
    congr 1
    rw [Finset.prod_eq_single x]
    · show (if x = x then cLoc m else 1) (s x) (s' x) = _
      rw [if_pos rfl]; unfold cLoc; rw [if_pos]
      refine ⟨h.1, ?_⟩; rw [h.2]; simp [rem]
    · intro y _ hy; show (if y = x then cLoc m else 1) (s y) (s' y) = _; rw [if_neg hy, one_apply, if_pos]; rw [h.2]; simp [rem, hy]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    by_cases hx : s' x m = true ∧ s x = Function.update (s' x) m false
    · have : ∃ y, y ≠ x ∧ s y ≠ s' y := by
        by_contra hc; push_neg at hc
        apply h; refine ⟨hx.1, ?_⟩
        funext y; by_cases hy : y = x
        · subst hy; rw [hx.2]; simp [rem]
        · rw [hc y hy]; simp [rem, hy]
      obtain ⟨y, hy, hne⟩ := this
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ y) (?_ : (if y = x then cLoc m else 1) (s y) (s' y) = 0))
      rw [if_neg hy, one_apply, if_neg hne]
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) (?_ : (if x = x then cLoc m else 1) (s x) (s' x) = 0))
      rw [if_pos rfl]; unfold cLoc; rw [if_neg hx]

lemma mord_eq (m : LMode) : mord m = FH.A.rkI1 m := rfl

lemma before_eq (o : S → ℕ) (ho : Function.Injective o) (x : S) (m : LMode) (T : Finset (S × LMode)) :
    FH.A.before (FH.A.rkM o FH.A.rkI1) (x, m) T =
      ∑ y, (if o y < o x then nocc (cfg T y) else 0) +
        (Finset.univ.filter (fun m' => mord m' < mord m ∧ cfg T x m' = true)).card := by
  have hb : ∀ i : LMode, mord i < 16 := by decide
  have key : ∀ p : S × LMode, (FH.A.rkM o FH.A.rkI1 p < FH.A.rkM o FH.A.rkI1 (x, m)) ↔
      (o p.1 < o x ∨ (p.1 = x ∧ mord p.2 < mord m)) := by
    rintro ⟨y, i⟩
    have h1 := hb i; have h2 := hb m
    unfold FH.A.rkM; rw [← mord_eq, ← mord_eq]; simp only
    constructor
    · intro h
      rcases lt_trichotomy (o y) (o x) with a | a | a
      · exact Or.inl a
      · exact Or.inr ⟨ho a, by omega⟩
      · omega
    · rintro (h | ⟨rfl, h⟩) <;> omega
  unfold FH.A.before
  have e : (T.filter fun k => FH.A.rkM o FH.A.rkI1 k < FH.A.rkM o FH.A.rkI1 (x, m)).card
      = ∑ y, ∑ i : LMode, if (o y < o x ∨ (y = x ∧ mord i < mord m)) ∧ cfg T y i = true then 1 else 0 := by
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.card_filter]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, cfg_apply, decide_eq_true_eq]
    tauto
  rw [e]
  have f : ∀ y, (∑ i : LMode, if (o y < o x ∨ (y = x ∧ mord i < mord m)) ∧ cfg T y i = true then 1 else 0)
      = (if o y < o x then nocc (cfg T y) else 0) + if y = x then
        (Finset.univ.filter (fun m' => mord m' < mord m ∧ cfg T x m' = true)).card else 0 := by
    intro y
    by_cases hy : y = x
    · subst hy; rw [Finset.card_filter]; simp
    · by_cases hl : o y < o x
      · unfold nocc; rw [Finset.card_filter]; simp [hy, hl]
      · simp [hy, hl]
  rw [Finset.sum_congr rfl fun y _ => f y, Finset.sum_add_distrib]; simp

/-- the annihilators of the two models agree -/
theorem cOp_cfg (o : S → ℕ) (ho : Function.Injective o) (x : S) (m : LMode) (T U : Finset (S × LMode)) :
    cOp o x m (cfg T) (cfg U) = FH.A.ann (FH.A.rkM o FH.A.rkI1) (x, m) T U := by
  rw [cOp_entry]; unfold FH.A.ann
  have h : (cfg U x m = true ∧ cfg T = rem (cfg U) x m) ↔ ((x, m) ∈ U ∧ T = U.erase (x, m)) := by
    have : rem (cfg U) x m = cfg (U.erase (x, m)) := by
      funext y i
      by_cases hy : y = x
      · subst hy; by_cases hi : i = m
        · subst hi; simp [rem, cfg_apply]
        · simp [rem, cfg_apply, hi]
      · simp [rem, cfg_apply, hy]
    rw [this, cfg.injective.eq_iff, cfg_apply, decide_eq_true_eq]
  by_cases hh : (x, m) ∈ U ∧ T = U.erase (x, m)
  · rw [if_pos (h.mpr hh), if_pos hh, before_eq o ho]
    have e : ∀ y, o y < o x → cfg T y = cfg U y := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; exact lt_irrefl _ hy
      funext i; rw [cfg_apply, cfg_apply, hh.2]; simp [hne]
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
    unfold sgn; congr 1
    refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [e y hy]
    · simp
  · rw [if_neg (fun a => hh (h.mp a)), if_neg hh]

/-- transport of a matrix of I_Model to A_Model -/
def tr {S : Type} [Fintype S] [DecidableEq S] (A : Matrix (S → Loc) (S → Loc) ℂ) : FH.A.Op (S × LMode) := A.submatrix cfg cfg
lemma tr_mul (A B : Matrix (S → Loc) (S → Loc) ℂ) : tr (A * B) = tr A * tr B := (submatrix_mul_equiv _ _ _ cfg _).symm
lemma tr_star (A : Matrix (S → Loc) (S → Loc) ℂ) : tr Aᴴ = (tr A)ᴴ := rfl
lemma tr_add (A B : Matrix (S → Loc) (S → Loc) ℂ) : tr (A + B) = tr A + tr B := rfl
lemma tr_neg (A : Matrix (S → Loc) (S → Loc) ℂ) : tr (-A) = -tr A := rfl
lemma tr_sub (A B : Matrix (S → Loc) (S → Loc) ℂ) : tr (A - B) = tr A - tr B := rfl
lemma tr_smul (c : ℂ) (A : Matrix (S → Loc) (S → Loc) ℂ) : tr (c • A) = c • tr A := rfl
lemma tr_one : tr (1 : Matrix (S → Loc) (S → Loc) ℂ) = 1 := submatrix_one_equiv cfg
lemma tr_zero : tr (0 : Matrix (S → Loc) (S → Loc) ℂ) = 0 := rfl
lemma tr_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (S → Loc) (S → Loc) ℂ) : tr (∑ i ∈ s, A i) = ∑ i ∈ s, tr (A i) := by
  ext a b; simp [tr, Matrix.sum_apply]
lemma tr_inj {A B : Matrix (S → Loc) (S → Loc) ℂ} (h : tr A = tr B) : A = B := by
  ext a b
  have := congrFun (congrFun h (cfg.symm a)) (cfg.symm b)
  simpa [tr] using this
lemma tr_c (o : S → ℕ) (ho : Function.Injective o) (x : S) (m : LMode) :
    tr (cOp o x m) = FH.A.ann (FH.A.rkM o FH.A.rkI1) (x, m) := by
  ext T U; exact cOp_cfg o ho x m T U

/-! ## CAR for `cOp` -/
variable (o : S → ℕ) (ho : Function.Injective o)
include ho
theorem c_c {x y : S} {m k : LMode} (h : (x, m) ≠ (y, k)) : cOp o x m * cOp o y k = -(cOp o y k * cOp o x m) := by
  apply tr_inj; rw [tr_neg, tr_mul, tr_mul, tr_c o ho, tr_c o ho]
  exact eq_neg_of_add_eq_zero_left (FH.A.car_ann _ (FH.A.rkM_inj ho) h)
theorem c_cd {x y : S} {m k : LMode} (h : (x, m) ≠ (y, k)) : cOp o x m * (cOp o y k)ᴴ = -((cOp o y k)ᴴ * cOp o x m) := by
  apply tr_inj; rw [tr_neg, tr_mul, tr_mul, tr_star, tr_c o ho, tr_c o ho]
  exact eq_neg_of_add_eq_zero_left (FH.A.car_mixed _ (FH.A.rkM_inj ho) h)
theorem c_cd_same (x : S) (m : LMode) : cOp o x m * (cOp o x m)ᴴ + (cOp o x m)ᴴ * cOp o x m = 1 := by
  apply tr_inj; rw [tr_add, tr_mul, tr_mul, tr_star, tr_c o ho, tr_one]
  exact FH.A.car_same _ _
theorem c_sq (x : S) (m : LMode) : cOp o x m * cOp o x m = 0 := by
  ext s s'
  rw [mul_apply, zero_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [cOp_entry, cOp_entry]
  by_cases h1 : s' x m = true ∧ t = rem s' x m
  · rw [if_neg (c := t x m = true ∧ s = rem t x m), zero_mul]
    rintro ⟨h, -⟩; rw [h1.2] at h; simp [rem] at h
  · rw [if_neg h1, mul_zero]
omit ho

lemma oT_inj (L : ℕ) [NeZero L] : Function.Injective (oT L) := FH.A.rTor_inj L

/-! ## The Hamiltonians and the pair operators agree -/
/-- the order used in A_Model -/
abbrev la (L : ℕ) [NeZero L] := FH.A.lay1 L
lemma tr_cT (L : ℕ) [NeZero L] (x : Site L) (m : LMode) : tr (cOp (oT L) x m) = FH.A.cc (la L) x m.1 m.2 := tr_c _ (oT_inj L) x m

lemma tr_hRaw (L : ℕ) [NeZero L] (x : Site L) : tr (hRaw (oT L) x) = FH.A.hraw (la L) x := by
  unfold hRaw FH.A.hraw FH.A.nn
  rw [tr_add, tr_neg, tr_smul, tr_sum, tr_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tr_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tr_add, tr_star, tr_mul, tr_star, tr_cT, tr_cT, conjTranspose_mul, conjTranspose_conjTranspose]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tr_mul, tr_mul, tr_mul, tr_star, tr_star, tr_cT, tr_cT]

lemma tr_Wop (L : ℕ) [NeZero L] (r : ℝ) (x y : Site L) : tr (Wop (oT L) r x y) = FH.A.WW (la L) r x y := by
  have e : ∀ F : ZMod 4 → ZMod 4 → Bool → FH.A.Op (Site L × LMode), ∑ i, ∑ j, ∑ σ, F i j σ = ∑ σ, ∑ i, ∑ j, F i j σ := by
    intro F
    rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  unfold Wop FH.A.WW
  rw [tr_neg, tr_sum]; congr 1
  simp only [tr_sum]
  rw [e]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tr_smul, tr_add, tr_star, tr_mul, tr_star, tr_cT, tr_cT, conjTranspose_mul, conjTranspose_conjTranspose]; rfl

/-- **the electron Hamiltonians of I_Model and A_Model are the same operator** -/
theorem tr_Hel (D : Local) (L : ℕ) [NeZero L] (ε : ℝ) : tr (Hel D L ε) = FH.A.Hel L D.r ε := by
  unfold Hel FH.A.Hel
  rw [tr_add, tr_smul, tr_sum, tr_sum]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => tr_hRaw L x
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool, tr_Wop, tr_Wop, add_comm]
    have h1 : Link.snd ((x, true) : Link L) = FH.A.step L false x := by
      unfold Link.snd e1 FH.A.step; ext <;> simp
    have h2 : Link.snd ((x, false) : Link L) = FH.A.step L true x := by
      unfold Link.snd e1 FH.A.step; ext <;> simp
    rw [h1, h2]; rfl

/-- the pair operators agree -/
theorem tr_Dop (L : ℕ) [NeZero L] (x : Site L) : tr (Dt L x) = FH.A.DD (la L) x := by
  unfold Dt Dop FH.A.DD
  rw [tr_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_smul, tr_sub, tr_mul, tr_mul, tr_cT, tr_cT, tr_cT, tr_cT]; rfl

#print axioms cOp_cfg
#print axioms c_cd
#print axioms tr_Hel
#print axioms tr_Dop
end FH.HR
