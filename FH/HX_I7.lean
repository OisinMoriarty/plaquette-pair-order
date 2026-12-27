/-
FH.HX_I7: Lemma I.7 (identities for symmetric spin states) proved: `I_7_proof : I_7`.
-/
import FH.HX_I6

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

def σ3 : Matrix Bool Bool ℂ := fun a b => if a = b then (if a then 1/2 else -(1/2)) else 0
section alg
variable {V : Type*} [Fintype V] [DecidableEq V]
def S3 (x : V) : Matrix (V → Bool) (V → Bool) ℂ := emb x σ3
/-- `O_f` -/
def OO (f : V → ℝ) : Matrix (V → Bool) (V → Bool) ℂ := ∑ x, (f x : ℂ) • S1 x
variable {S : Type} [Fintype S] [DecidableEq S]
lemma emb_lin (x : S) (A B : Matrix Bool Bool ℂ) (c : ℂ) : emb x (A + c • B) = emb x A + c • emb x B := by rw [emb_add, emb_smul]
lemma s21 (x : S) : S2 x * S1 x = S1 x * S2 x + (-Complex.I) • S3 x := by
  unfold S1 S2 S3; rw [emb_mul, emb_mul, ← emb_lin]; congr 1
  ext a b; cases a <;> cases b <;> simp [σ1, σ2, σ3, mul_apply] <;> ring
lemma s31 (x : S) : S3 x * S1 x = S1 x * S3 x + Complex.I • S2 x := by
  unfold S1 S2 S3; rw [emb_mul, emb_mul, ← emb_lin]; congr 1
  ext a b; cases a <;> cases b <;> simp [σ1, σ2, σ3, mul_apply] <;> ring_nf <;> simp <;> ring
lemma s12anti (x : S) : S1 x * S2 x = -(S2 x * S1 x) := by
  unfold S1 S2; rw [emb_mul, emb_mul]
  have : σ1 * σ2 = (-1:ℂ) • (σ2 * σ1) := by ext a b; cases a <;> cases b <;> simp [σ1, σ2, mul_apply] <;> ring
  rw [this, emb_smul]; simp
lemma s1sq (x : S) : S1 x * S1 x = (1/4:ℂ) • 1 := by
  unfold S1; rw [emb_mul, ← emb_one x, ← emb_smul]; congr 1
  ext a b; cases a <;> cases b <;> simp [σ1, mul_apply] <;> norm_num
lemma s2sq (x : S) : S2 x * S2 x = (1/4:ℂ) • 1 := by
  unfold S2; rw [emb_mul, ← emb_one x, ← emb_smul]; congr 1
  ext a b; cases a <;> cases b <;> simp [σ2, mul_apply] <;> ring_nf <;> simp <;> norm_num
lemma s2O (f : S → ℝ) (x : S) : S2 x * OO f = OO f * S2 x + (-(Complex.I * f x)) • S3 x := by
  unfold OO; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (Finset.univ) (fun i => (f i : ℂ) • S1 i * S2 x) (Finset.mem_univ x)]
  have : ∑ i ∈ Finset.univ.erase x, S2 x * ((f i : ℂ) • S1 i) = ∑ i ∈ Finset.univ.erase x, (f i : ℂ) • S1 i * S2 x :=
    Finset.sum_congr rfl fun i hi => by rw [mul_smul_comm, smul_mul_assoc]; unfold S1 S2; rw [emb_comm (Finset.ne_of_mem_erase hi).symm]
  rw [this, mul_smul_comm, smul_mul_assoc, s21]; module
lemma s3O (f : S → ℝ) (x : S) : S3 x * OO f = OO f * S3 x + (Complex.I * f x) • S2 x := by
  unfold OO; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (Finset.univ) (fun i => (f i : ℂ) • S1 i * S3 x) (Finset.mem_univ x)]
  have : ∑ i ∈ Finset.univ.erase x, S3 x * ((f i : ℂ) • S1 i) = ∑ i ∈ Finset.univ.erase x, (f i : ℂ) • S1 i * S3 x :=
    Finset.sum_congr rfl fun i hi => by rw [mul_smul_comm, smul_mul_assoc]; unfold S1 S3; rw [emb_comm (Finset.ne_of_mem_erase hi).symm]
  rw [this, mul_smul_comm, smul_mul_assoc, s31]; module
lemma s1O (f : S → ℝ) (x : S) : S1 x * OO f = OO f * S1 x := by
  unfold OO; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, S1c]
/-- commuting past `O_f` for a product -/
lemma prodO {n : Type*} [Fintype n] [DecidableEq n] {a b c d O : Matrix n n ℂ} {u v : ℂ} (h1 : a * O = O * a + u • c) (h2 : b * O = O * b + v • d) :
    a * b * O = O * (a * b) + (u • (c * b) + v • (a * d)) := by
  rw [mul_assoc, h2, mul_add, ← mul_assoc, h1, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]; abel
/-- the double bracket of one edge term -/
theorem dbl (f : S → ℝ) (x y : S) : brk (OO f) (brk (-(S1 x * S1 y) - S2 x * S2 y) (OO f)) =
    ((f x^2 + f y^2 : ℝ) : ℂ) • (S2 x * S2 y) - ((2 * (f x * f y) : ℝ) : ℂ) • (S3 x * S3 y) := by
  have b1 : S1 x * S1 y * OO f = OO f * (S1 x * S1 y) := by rw [mul_assoc, s1O, ← mul_assoc, s1O, mul_assoc]
  have b2 := prodO (s2O f x) (s2O f y)
  have t1 := prodO (s3O f x) (s2O f y)
  have t2 := prodO (s2O f x) (s3O f y)
  have i1 : brk (-(S1 x * S1 y) - S2 x * S2 y) (OO f) = (Complex.I * f x) • (S3 x * S2 y) + (Complex.I * f y) • (S2 x * S3 y) := by
    unfold brk; rw [sub_mul, neg_mul, b1, b2, mul_sub, mul_neg]; module
  rw [i1]; unfold brk
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, t1, t2, mul_add, mul_smul_comm, mul_smul_comm]
  simp only [smul_add, smul_smul]
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  have e1 : Complex.I * ↑(f x) * (Complex.I * ↑(f x)) = -(f x : ℂ)^2 := by linear_combination (f x : ℂ)^2 * I2
  have e2 : Complex.I * ↑(f x) * (-(Complex.I * ↑(f y))) = (f x : ℂ) * f y := by linear_combination (-(f x : ℂ) * f y) * I2
  have e3 : Complex.I * ↑(f y) * (-(Complex.I * ↑(f x))) = (f x : ℂ) * f y := by linear_combination (-(f x : ℂ) * f y) * I2
  have e4 : Complex.I * ↑(f y) * (Complex.I * ↑(f y)) = -(f y : ℂ)^2 := by linear_combination (f y : ℂ)^2 * I2
  rw [e1, e2, e3, e4]; module
end alg

section St
variable {L : ℕ} [NeZero L] {σ : SOp L}
lemma s3_S (x : Site L) : s3 L x = S3 x := by
  unfold s3 S3 bS; rw [emb_star, emb_mul, ← emb_one x, ← emb_smul, sub_eq_add_neg]
  have : -(emb x ((1/2:ℂ) • (1 : Matrix Bool Bool ℂ)) : SOp L) = emb x ((-1:ℂ) • ((1/2:ℂ) • (1 : Matrix Bool Bool ℂ))) := by rw [emb_smul, emb_smul, emb_smul, emb_one]; simp
  rw [this, ← emb_add]; congr 1
  ext a b; cases a <;> cases b <;> simp [σ3, mul_apply, conjTranspose_apply] <;> norm_num
lemma Of_S (f : Site L → ℝ) : Of f = OO f := by unfold Of OO; simp only [s1_S]
lemma ex_perm (g : Site L ≃ Site L) (h : permS g σ = σ) (M : SOp L) : ex σ (M.submatrix (fun s x => s (g x)) (fun s x => s (g x))) = ex σ M := by
  let r : Spin L ≃ Spin L := ⟨fun s x => s (g x), fun s x => s (g.symm x), fun s => by funext x; simp, fun s => by funext x; simp⟩
  unfold ex trace; simp only [diag_apply, mul_apply]
  rw [← Equiv.sum_comp r (fun s => ∑ s', σ s s' * M s' s)]; refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp r (fun s' => σ (r s) s' * M s' (r s))]; refine Finset.sum_congr rfl fun s' _ => ?_
  have := congrFun (congrFun h s) s'
  show σ s s' * M (r s') (r s) = _
  rw [← this]; rfl
lemma emb_perm (g : Site L ≃ Site L) (x : Site L) (O : Matrix Bool Bool ℂ) :
    (emb x O : SOp L).submatrix (fun s x => s (g x)) (fun s x => s (g x)) = emb (g x) O := by
  ext s s'; rw [submatrix_apply, emb_entry, emb_entry]
  have : (∀ y, y ≠ x → s (g y) = s' (g y)) ↔ ∀ y, y ≠ g x → s y = s' y := by
    constructor
    · intro h y hy; have := h (g.symm y) (fun e => hy (by rw [← e]; simp)); simpa using this
    · intro h y hy; exact h (g y) (fun e => hy (g.injective e))
  simp only [this]
lemma ex_pair (g : Site L ≃ Site L) (h : permS g σ = σ) (x y : Site L) (O O' : Matrix Bool Bool ℂ) :
    ex σ (emb (g x) O * emb (g y) O') = ex σ (emb x O * emb y O') := by
  let r : Spin L ≃ Spin L := ⟨fun s x => s (g x), fun s x => s (g.symm x), fun s => by funext x; simp, fun s => by funext x; simp⟩
  rw [← ex_perm g h (emb x O * emb y O'), ← emb_perm, ← emb_perm]
  congr 1; exact submatrix_mul_equiv _ _ _ r _
lemma ex_trans (h : TransInv σ) (x y a : Site L) (O O' : Matrix Bool Bool ℂ) : ex σ (emb (x + a) O * emb (y + a) O') = ex σ (emb x O * emb y O') :=
  ex_pair (Equiv.addRight a) (h a) x y O O'
lemma ex_tr0 (h : TransInv σ) (x y : Site L) (O O' : Matrix Bool Bool ℂ) : ex σ (emb x O * emb y O') = ex σ (emb 0 O * emb (y - x) O') := by
  have := ex_trans h 0 (y - x) x O O'; rw [zero_add, sub_add_cancel] at this; exact this
/-- the correlation `G` -/
def Gc (σ : SOp L) (r : Site L) : ℝ := (ex σ (S1 0 * S1 r)).re
lemma vq_G (q : Site L) : vq σ q = ∑ r, Real.cos (pdot q r) * Gc σ r := by unfold vq Gc; simp only [s1_S]
section Sym
variable (hσ : Symm σ)
include hσ
lemma ex_occ {A : SOp L} (h : ∀ s s', A s s' ≠ 0 → occ s ≠ occ s') : ex σ A = 0 := by
  unfold ex trace; refine Finset.sum_eq_zero fun s _ => ?_
  rw [diag_apply, mul_apply]; refine Finset.sum_eq_zero fun s' _ => ?_
  by_contra hn
  exact h s' s (right_ne_zero_of_mul hn) (hσ.axial s s' (left_ne_zero_of_mul hn)).symm
/-- transposition -/
lemma ex_T (A : SOp L) : ex σ Aᵀ = ex σ A := by
  have hs : σᵀ = σ := by
    ext s s'; have h1 := congrFun (congrFun hσ.st.herm s) s'
    rw [conjTranspose_apply] at h1; rw [transpose_apply, ← h1]; exact (hσ.creal s' s).symm
  unfold ex; conv_lhs => rw [← hs, ← transpose_mul, trace_transpose, trace_mul_comm]
lemma bS_ap (x : Site L) (s s' : Spin L) : bS L x s s' ≠ 0 → occ s' = occ s + 1 := by
  intro h; obtain ⟨a, b⟩ := emb_ne h
  have a' : s x = false ∧ s' x = true := by by_contra hh; rw [if_neg hh] at a; exact a rfl
  unfold occ
  have : Finset.univ.filter (fun y => s' y = true) = insert x (Finset.univ.filter fun y => s y = true) := by
    ext y; by_cases hh : y = x
    · subst hh; simp [a'.2]
    · simp [hh, b y hh]
  rw [this, Finset.card_insert_of_notMem (by simp [a'.1])]
lemma ex_bb (x y : Site L) : ex σ (bS L x * bS L y) = 0 := by
  refine ex_occ hσ fun s s' h => ?_
  rw [mul_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have := bS_ap hσ x s t (left_ne_zero_of_mul ht); have := bS_ap hσ y t s' (right_ne_zero_of_mul ht); omega
lemma ex_dd (x y : Site L) : ex σ ((bS L x)ᴴ * (bS L y)ᴴ) = 0 := by
  refine ex_occ hσ fun s s' h => ?_
  rw [mul_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul ht; have h2 := right_ne_zero_of_mul ht
  rw [conjTranspose_apply, star_ne_zero] at h1 h2
  have := bS_ap hσ x t s h1; have := bS_ap hσ y s' t h2; omega
lemma bT (x : Site L) : (bS L x)ᵀ = (bS L x)ᴴ := by
  unfold bS; rw [emb_star]; ext s s'; rw [transpose_apply, emb_entry, emb_entry]
  have : (∀ y, y ≠ x → s' y = s y) ↔ ∀ y, y ≠ x → s y = s' y := ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  simp only [this, conjTranspose_apply]; split_ifs <;> simp
/-- `σ(b b†) = σ(b† b)`: bit reversal on one site, commutation on two -/
lemma ex_sw (x y : Site L) : ex σ (bS L x * (bS L y)ᴴ) = ex σ ((bS L x)ᴴ * bS L y) := by
  by_cases h : x = y
  · subst h
    let r : Spin L ≃ Spin L := ⟨flipS, flipS, fun s => by funext x; simp [flipS], fun s => by funext x; simp [flipS]⟩
    have e : ((bS L x)ᴴ * bS L x) = (bS L x * (bS L x)ᴴ).submatrix r r := by
      rw [← submatrix_mul_equiv _ _ r r r]
      have fl : ∀ (O : Matrix Bool Bool ℂ), (emb x O : SOp L).submatrix r r = emb x (fun a b => O (!a) (!b)) := by
        intro O; ext s s'; rw [submatrix_apply, emb_entry, emb_entry]
        have : (∀ y, y ≠ x → r s y = r s' y) ↔ ∀ y, y ≠ x → s y = s' y := by
          constructor <;> intro h y hy <;> have := h y hy <;> simpa [r, flipS] using this
        simp only [this]; rfl
      unfold bS; rw [emb_star, fl, fl]; congr 2 <;> ext a b <;> cases a <;> cases b <;> simp [conjTranspose_apply]
    rw [e]; unfold ex trace; simp only [diag_apply, mul_apply (M := σ)]
    rw [← Equiv.sum_comp r]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Equiv.sum_comp r]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [submatrix_apply]; have := hσ.flip s s'; show σ (flipS s) (flipS s') * _ = _; rw [this]
  · have : bS L x * (bS L y)ᴴ = (bS L y)ᴴ * bS L x := by unfold bS; rw [emb_star, emb_comm h]
    rw [this, ← ex_T hσ, transpose_mul, bT hσ, ← bT hσ y, transpose_transpose]
lemma bS1 (x : Site L) : S1 x = (1/2:ℂ) • (bS L x + (bS L x)ᴴ) := (s1_S x).symm
lemma bS2 (x : Site L) : S2 x = (Complex.I/2) • (bS L x - (bS L x)ᴴ) := (s2_S x).symm
lemma ex11 (x y : Site L) : ex σ (S1 x * S1 y) = 1/2 * ex σ ((bS L x)ᴴ * bS L y) := by
  rw [bS1 hσ x, bS1 hσ y, smul_mul_smul_comm, ex_smul', add_mul, mul_add, mul_add, ex_add', ex_add', ex_add', ex_bb hσ, ex_dd hσ, ex_sw hσ]; ring
lemma ex22 (x y : Site L) : ex σ (S2 x * S2 y) = ex σ (S1 x * S1 y) := by
  rw [ex11 hσ, bS2 hσ x, bS2 hσ y, smul_mul_smul_comm, ex_smul', sub_mul, mul_sub, mul_sub, ex_sub', ex_sub', ex_sub', ex_bb hσ, ex_dd hσ, ex_sw hσ]
  linear_combination (-1/2 * ex σ ((bS L x)ᴴ * bS L y)) * Complex.I_sq
lemma ex11G (x y : Site L) : ex σ (S1 x * S1 y) = (Gc σ (y - x) : ℂ) := by
  have h : ex σ (S1 x * S1 y) = ex σ (S1 0 * S1 (y - x)) := ex_tr0 hσ.trans x y σ1 σ1
  rw [h]; refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]; refine ex_real hσ.st.herm ?_
  unfold Herm; rw [conjTranspose_mul, show (S1 (y-x))ᴴ = S1 (y-x) from S1h _, show (S1 (0:Site L))ᴴ = S1 0 from S1h _, S1c]
lemma exbb (x y : Site L) : ex σ ((bS L x)ᴴ * bS L y) = ((2 * Gc σ (y - x) : ℝ) : ℂ) := by
  have := ex11 hσ x y; rw [ex11G hσ] at this; push_cast; linear_combination (-2) * this
lemma G_neg (r : Site L) : Gc σ (-r) = Gc σ r := by
  have h1 := ex11G hσ 0 r; have h2 := ex11G hσ r 0
  rw [S1c, h1, sub_zero, zero_sub] at h2; exact_mod_cast h2.symm
lemma G_zero : Gc σ (0 : Site L) = 1/4 := by
  unfold Gc; rw [s1sq, ex_smul', ex_one hσ.st]; norm_num
lemma ex_sq (a b c : Bool) (y : Site L) (O O' : Matrix Bool Bool ℂ) : ex σ (emb 0 O * emb (sq L a b c y) O') = ex σ (emb 0 O * emb y O') := by
  have := ex_pair (sqE L a b c) (hσ.square a b c) 0 y O O'
  have h0 : sqE L a b c 0 = 0 := by show sq L a b c 0 = 0; cases a <;> cases b <;> cases c <;> simp [HI.sq]
  rw [h0] at this; exact this
lemma G_sq (a b c : Bool) (y : Site L) : Gc σ (sq L a b c y) = Gc σ y := by unfold Gc S1; rw [ex_sq hσ]
lemma sq_e : sq L false false true (e1 L false) = e1 L true := by simp [HI.sq, e1]
lemma G_e (j : Bool) : Gc σ (e1 L j) = Gc σ (e1 L false) := by
  cases j
  · rfl
  · rw [← sq_e hσ, G_sq hσ]
lemma ex_edge (e : Link L) (O O' : Matrix Bool Bool ℂ) : ex σ (emb e.fst O * emb e.snd O') = ex σ (emb 0 O * emb (e1 L false) O') := by
  rw [ex_tr0 hσ.trans, show e.snd - e.fst = e1 L e.2 by simp [Link.fst, Link.snd]]
  cases e.2
  · rfl
  · rw [← sq_e hσ, ex_sq hσ]
lemma cardLink : (∑ _e : Link L, (1:ℝ)) = 2 * Nn L := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]; unfold Nn; push_cast; simp; ring
lemma exHX (h4 : 4 ≤ L) : ex σ (HX L) = ((-(4 * Nn L * Gc σ (e1 L false)) : ℝ) : ℂ) := by
  rw [HX_S h4, ex_sum']
  have : ∀ e : Link L, ex σ (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) = ((-(2 * Gc σ (e1 L false)) * 1 : ℝ) : ℂ) := by
    intro e
    have n : -(S1 e.fst * S1 e.snd) = (-1:ℂ) • (S1 e.fst * S1 e.snd) := by simp
    rw [ex_sub', ex22 hσ, n, ex_smul', ex11G hσ, show e.snd - e.fst = e1 L e.2 by simp [Link.fst, Link.snd], G_e hσ]; push_cast; ring
  simp only [this]; rw [← Complex.ofReal_sum, ← Finset.mul_sum, cardLink hσ]; congr 1; ring
lemma NnR : Nn L ≠ 0 := Nn_pos.ne'
lemma eσ_G (h4 : 4 ≤ L) : eσ σ = 4 * Gc σ (e1 L false) := by
  unfold eσ; rw [exHX hσ h4, Complex.ofReal_re]; have := NnR hσ; field_simp
end Sym

/-! ## characters -/
lemma cos_chi (q x : Site L) : Real.cos (pdot q x) = (chi q x).re := by
  unfold chi; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
lemma sin_chi' (q x : Site L) : Real.sin (pdot q x) = (chi q x).im := by
  unfold chi; rw [mul_comm, Complex.exp_ofReal_mul_I_im]
lemma cos_pj (q : Site L) (j : Bool) : Real.cos (pj q j) = Real.cos (pdot q (e1 L j)) := by
  have h := exp_mom (L := L) (co q j) 1
  rw [mul_one] at h; rw [cos_chi, chi_om, dt_e1, ← h]
  by_cases h1 : L = 1
  · subst h1; have h0 : co q j = 0 := Subsingleton.elim _ _
    unfold pj; rw [h0, (mom_eq_zero (0:ZMod 1)).mpr rfl]; simp
  · haveI : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
    rw [ZMod.val_one, Nat.cast_one, mul_one, mul_comm, Complex.exp_ofReal_mul_I_re]; rfl
lemma cos_neg_x (q x : Site L) : Real.cos (pdot q (-x)) = Real.cos (pdot q x) := by rw [cos_chi, cos_chi, ← chi_conj, Complex.conj_re]
lemma sum_cos (x : Site L) : ∑ q : Site L, Real.cos (pdot q x) = if x = 0 then Nn L else 0 := by
  simp only [cos_chi]; rw [← Complex.re_sum, chi_sum_q]; split_ifs <;> simp
lemma cos_mul_cos (q x y : Site L) : Real.cos (pdot q x) * Real.cos (pdot q y) = (Real.cos (pdot q (x + y)) + Real.cos (pdot q (x - y))) / 2 := by
  rw [sub_eq_add_neg]; simp only [cos_chi, chi_add, ← chi_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
/-- Fourier inversion of `G` -/
lemma inv_G (hσ : Symm σ) (a : Site L) : ∑ q, Real.cos (pdot q a) * vq σ q = Nn L * Gc σ a := by
  simp only [vq_G, Finset.mul_sum]; rw [Finset.sum_comm]
  have : ∀ r, ∑ q, Real.cos (pdot q a) * (Real.cos (pdot q r) * Gc σ r) = ((if r = -a then Nn L * Gc σ r else 0) + if r = a then Nn L * Gc σ r else 0) / 2 := by
    intro r
    have : ∀ q, Real.cos (pdot q a) * (Real.cos (pdot q r) * Gc σ r) = (Real.cos (pdot q (a + r)) + Real.cos (pdot q (a - r))) * (Gc σ r / 2) := fun q => by
      rw [← mul_assoc, cos_mul_cos]; ring
    simp only [this]; rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_cos, sum_cos]
    have e1 : a + r = 0 ↔ r = -a := by rw [add_comm]; exact add_eq_zero_iff_eq_neg
    have e2 : a - r = 0 ↔ r = a := by rw [sub_eq_zero]; exact eq_comm
    simp only [e1, e2]; split_ifs <;> ring
  simp only [this]; rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]; rw [G_neg hσ]; ring
/-- autocorrelation of a real mode -/
lemma mode_corr {q : Site L} {f : Site L → ℝ} (h : IsMode q f) (r : Site L) : ∑ x, f x * f (x + r) = Real.cos (pdot q r) := by
  have hN := (Nn_pos (L := L)); have hN' := hN.ne'
  have B : ∑ x : Site L, (chi q x * chi q (x + r)).re = if q = -q then Nn L * Real.cos (pdot q r) else 0 := by
    have : ∀ x, chi q x * chi q (x + r) = chi (q + q) x * chi q r := fun x => by rw [chi_add, chi_add', mul_assoc]
    simp only [this]; rw [← Complex.re_sum, ← Finset.sum_mul, chi_sum_x]
    have e : q + q = 0 ↔ q = -q := add_eq_zero_iff_eq_neg
    simp only [e]; split_ifs
    · rw [Complex.re_ofReal_mul, cos_chi]
    · simp
  have A : ∑ x : Site L, (conj (chi q x) * chi q (x + r)).re = Nn L * Real.cos (pdot q r) := by
    have : ∀ x, conj (chi q x) * chi q (x + r) = chi q r := fun x => by rw [chi_add, ← mul_assoc, chi_unit, one_mul]
    simp only [this]; rw [Finset.sum_const, Finset.card_univ, ← cos_chi, nsmul_eq_mul]; congr 1
    have := card_site (L := L); exact_mod_cast this
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl | rfl⟩
  · have : ∀ x, Real.cos (pdot q x) / Real.sqrt (Nn L) * (Real.cos (pdot q (x + r)) / Real.sqrt (Nn L)) = ((conj (chi q x) * chi q (x + r)).re + (chi q x * chi q (x + r)).re) / (2 * Nn L) := fun x => by
      rw [div_mul_div_comm, Real.mul_self_sqrt hN.le, cos_chi, cos_chi]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; field_simp; ring
    simp only [this]; rw [← Finset.sum_div, Finset.sum_add_distrib, A, B, if_pos h1]; field_simp; ring
  · have : ∀ x, Real.sqrt (2 / Nn L) * Real.cos (pdot q x) * (Real.sqrt (2 / Nn L) * Real.cos (pdot q (x + r))) = ((conj (chi q x) * chi q (x + r)).re + (chi q x * chi q (x + r)).re) / Nn L := fun x => by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), cos_chi, cos_chi]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; field_simp; ring
    simp only [this]; rw [← Finset.sum_div, Finset.sum_add_distrib, A, B, if_neg h1]; field_simp; ring
  · have : ∀ x, Real.sqrt (2 / Nn L) * Real.sin (pdot q x) * (Real.sqrt (2 / Nn L) * Real.sin (pdot q (x + r))) = ((conj (chi q x) * chi q (x + r)).re - (chi q x * chi q (x + r)).re) / Nn L := fun x => by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), sin_chi', sin_chi']; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; field_simp; ring
    simp only [this]; rw [← Finset.sum_div, Finset.sum_sub_distrib, A, B, if_neg h1]; field_simp; ring

/-! ## the energy bounds -/
/-- energy of a rotated state is at least `E_X` -/
lemma rot_ge (hσ : IsState σ) {U : SOp L} (hU : U * Uᴴ = 1) : EX L ≤ (ex σ (Uᴴ * HX L * U)).re := by
  have hU' := mul_eq_one_comm.mp hU
  have st : IsState (U * σ * Uᴴ) := ⟨hσ.herm.conj U, fun v => by
      have : ev v (U * σ * Uᴴ) = ev (act Uᴴ v) σ := by unfold ev; rw [act_mul, act_mul, inner_act]
      rw [this]; exact hσ.pos _, by rw [trace_mul_comm, ← mul_assoc, hU', one_mul]; exact hσ.tr⟩
  have h := ex_ge_gs st (HX L)
  have e : ex (U * σ * Uᴴ) (HX L) = ex σ (Uᴴ * HX L * U) := by
    unfold ex; calc _ = (U * (σ * Uᴴ * HX L)).trace := by simp only [mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [mul_assoc]
  rw [e] at h; exact h
/-- all spins along axis 1 -/
lemma EX_le (h4 : 4 ≤ L) : EX L ≤ -(Nn L / 2) := by
  let c : ℝ := (Real.sqrt (Fintype.card (Spin L)))⁻¹
  have hc : 0 < (Fintype.card (Spin L) : ℝ) := by exact_mod_cast Fintype.card_pos
  let v : Vec (Spin L) := WithLp.toLp 2 fun _ => (c : ℂ)
  have hv : ‖v‖ = 1 := by
    have : ‖v‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; show ∑ _s : Spin L, ‖(c:ℂ)‖^2 = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']
    nlinarith [norm_nonneg v]
  have h1 : ∀ x : Site L, act (S1 x) v = (1/2:ℂ) • v := by
    intro x; ext s; rw [act_apply]; show ∑ s', S1 x s s' * (c:ℂ) = 1/2 * (c:ℂ)
    rw [← Finset.sum_mul]; congr 1
    rw [Finset.sum_eq_single (Function.update s x (!s x))]
    · unfold S1; rw [emb_entry, if_pos (fun y hy => by rw [Function.update_of_ne hy]), Function.update_self]; cases s x <;> simp [σ1]
    · intro t _ ht; by_contra hn
      obtain ⟨a, b⟩ := emb_ne hn; apply ht; funext y; by_cases hy : y = x
      · subst hy; rw [Function.update_self]; revert a; cases s y <;> cases t y <;> simp [σ1]
      · rw [Function.update_of_ne hy, b y hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have vv : (inner ℂ v v : ℂ) = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have t1 : ∀ x y : Site L, ev v (S1 x * S1 y) = 1/4 := by
    intro x y; unfold ev; rw [act_mul, h1, act_vsmul, h1, inner_smul_right, inner_smul_right, vv]; norm_num
  have t2 : ∀ x y : Site L, x ≠ y → ev v (S2 x * S2 y) = 0 := by
    intro x y hxy
    have a1 : ev v (S1 x * (S2 x * S2 y)) = 1/2 * ev v (S2 x * S2 y) := by
      unfold ev; rw [act_mul, show S1 x = (S1 x)ᴴ from (S1h x).symm, ← inner_act_left, h1, inner_smul_left]; congr 1; norm_num [Complex.conj_ofNat]
    have a2 : ev v (S2 x * S2 y * S1 x) = 1/2 * ev v (S2 x * S2 y) := by
      unfold ev; rw [act_mul, h1, act_vsmul, inner_smul_right]
    have a3 : S1 x * (S2 x * S2 y) = -(S2 x * S2 y * S1 x) := by
      have : S2 y * S1 x = S1 x * S2 y := by unfold S1 S2; exact emb_comm hxy.symm _ _
      rw [mul_assoc (S2 x), this, ← mul_assoc, ← mul_assoc, s12anti, neg_mul]
    rw [a3, Cut.ev_neg', a2] at a1; linear_combination (-1) * a1
  have := gs_le (HX L) v hv
  have e : ev v (HX L) = ((-(1/4) * (2 * Nn L) : ℝ) : ℂ) := by
    have cl : (∑ _e : Link L, (1:ℝ)) = 2 * Nn L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]; unfold Nn; push_cast; simp; ring
    rw [HX_S h4, ev_sum, ← cl, Finset.mul_sum, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    have hne : e.fst ≠ e.snd := by
      intro h; have h0 : e1 L e.2 = 0 := by simpa [Link.fst, Link.snd] using h
      haveI : Fact (1 < L) := ⟨by omega⟩
      cases h2 : e.2 <;> rw [h2] at h0 <;> simp [e1] at h0
    rw [Cut.ev_sub', Cut.ev_neg', t1, t2 _ _ hne]; push_cast; ring
  rw [e, Complex.ofReal_re] at this; unfold EX; linarith

/-- parity of a site -/
def pari (x : Site L) : Bool := decide ((x.1.val + x.2.val) % 2 = 1)
lemma pari_e (hE : Even L) (e : Link L) : pari e.snd = !pari e.fst := by
  have v1 : ∀ u : ZMod L, (u + 1).val % 2 = (u.val + 1) % 2 := by
    intro u; have := ZMod.val_lt u
    by_cases h : u.val + 1 < L
    · rw [v_succ h]
    · have h2 : u + 1 = 0 := by
        have : ((u.val + 1 : ℕ) : ZMod L) = 0 := by rw [show u.val + 1 = L by omega]; simp
        push_cast at this; simpa using this
      rw [h2, ZMod.val_zero]; obtain ⟨m, hm⟩ := hE; omega
  obtain ⟨⟨a, b⟩, j⟩ := e
  unfold pari; cases j <;> simp only [Link.fst, Link.snd, e1, Bool.false_eq_true, if_false, if_true, Prod.mk_add_mk, add_zero]
  · have := v1 a; by_cases h : (a.val + b.val) % 2 = 1 <;> simp [h] <;> omega
  · have := v1 b; by_cases h : (a.val + b.val) % 2 = 1 <;> simp [h] <;> omega
/-- one-site rotation about axis 1 by a quarter turn, `±`, times `√2` -/
def tt (k : Bool) : Matrix Bool Bool ℂ := fun a b => if a = b then 1 else if k then Complex.I else -Complex.I
def rr (k : Bool) : Matrix Bool Bool ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • tt k
lemma r2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1/2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma rr_c (k : Bool) (O : Matrix Bool Bool ℂ) : (rr k)ᴴ * O * rr k = (1/2:ℂ) • ((tt k)ᴴ * O * tt k) := by
  unfold rr; rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, smul_mul_smul_comm, r2]
lemma rr_u (k : Bool) : (rr k)ᴴ * rr k = 1 := by
  have := rr_c k 1; rw [mul_one, mul_one] at this; rw [this]
  ext a b; cases k <;> cases a <;> cases b <;> simp [mul_apply, conjTranspose_apply, tt] <;> norm_num
lemma rr_1 (k : Bool) : (rr k)ᴴ * σ1 * rr k = σ1 := by
  rw [rr_c]; ext a b; cases k <;> cases a <;> cases b <;> simp [mul_apply, conjTranspose_apply, tt, σ1] <;> ring_nf <;> simp <;> norm_num
lemma rr_2 (k : Bool) : (rr k)ᴴ * σ2 * rr k = (if k then (1:ℂ) else -1) • σ3 := by
  rw [rr_c]; ext a b; cases k <;> cases a <;> cases b <;> simp [mul_apply, conjTranspose_apply, tt, σ2, σ3] <;> ring_nf <;> simp <;> norm_num
lemma rot_emb (κ : Site L → Bool) (x : Site L) (O : Matrix Bool Bool ℂ) :
    (prodEmb fun x => rr (κ x) : SOp L)ᴴ * emb x O * prodEmb (fun x => rr (κ x)) = emb x ((rr (κ x))ᴴ * O * rr (κ x)) := by
  unfold emb; rw [prodEmb_star, prodEmb_mul, prodEmb_mul]; congr 1; funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h, rr_u]
/-- the rotated edge energies -/
lemma rot_edge {σ : SOp L} (hσ : Symm σ) (h4 : 4 ≤ L) (κ : Site L → Bool) (s : ℝ) (hs : ∀ e : Link L, (if κ e.fst then (1:ℂ) else -1) * (if κ e.snd then (1:ℂ) else -1) = s) :
    EX L ≤ -(2 * Nn L * (Gc σ (e1 L false) + s * zσ σ)) := by
  set U : SOp L := prodEmb fun x => rr (κ x) with hU
  have u1 : Uᴴ * U = 1 := by rw [hU, prodEmb_star, prodEmb_mul]; simp only [rr_u]; exact prodEmb_one
  have u2 := mul_eq_one_comm.mp u1
  have h := rot_ge hσ.st u2
  have pr : ∀ A B : SOp L, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := fun A B => by
    calc _ = Uᴴ * A * 1 * B * U := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← u2]; simp only [mul_assoc]
  have a1 : ∀ x, Uᴴ * S1 x * U = S1 x := fun x => by unfold S1; rw [hU, rot_emb, rr_1]
  have a2 : ∀ x, Uᴴ * S2 x * U = (if κ x then (1:ℂ) else -1) • S3 x := fun x => by unfold S2 S3; rw [hU, rot_emb, rr_2, emb_smul]
  have z0 : (ex σ (S3 0 * S3 (e1 L false))) = (zσ σ : ℂ) := by
    refine Complex.ext (by unfold zσ; rw [s3_S, s3_S, Complex.ofReal_re]) ?_
    rw [Complex.ofReal_im]; refine ex_real hσ.st.herm ?_
    have s3h : ∀ x : Site L, (S3 x)ᴴ = S3 x := fun x => by unfold S3; rw [emb_star]; congr 1; ext a b; cases a <;> cases b <;> simp [σ3]
    have ne : (e1 L false) ≠ 0 := by haveI : Fact (1 < L) := ⟨by omega⟩; simp [e1]
    unfold Herm; rw [conjTranspose_mul, s3h, s3h]; unfold S3; exact emb_comm ne _ _
  have : ex σ (Uᴴ * HX L * U) = ((-(Gc σ (e1 L false) + s * zσ σ) * (2 * Nn L) : ℝ) : ℂ) := by
    rw [HX_S h4, Finset.mul_sum, Finset.sum_mul, ex_sum', ← cardLink hσ, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have n : -(S1 e.fst * S1 e.snd) = (-1:ℂ) • (S1 e.fst * S1 e.snd) := by simp
    rw [mul_sub, sub_mul, pr (S2 e.fst), a2, a2, smul_mul_smul_comm, hs, n, mul_smul_comm, smul_mul_assoc, pr, a1, a1, ex_sub', ex_smul', ex_smul',
      ex11G hσ, show e.snd - e.fst = e1 L e.2 by simp [Link.fst, Link.snd], G_e hσ, show ex σ (S3 e.fst * S3 e.snd) = zσ σ from (ex_edge hσ e σ3 σ3).trans z0]
    push_cast; ring
  rw [this, Complex.ofReal_re] at h; linarith

lemma brk_suml {n ι : Type*} [Fintype n] [DecidableEq n] (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) : brk (∑ i ∈ s, A i) B = ∑ i ∈ s, brk (A i) B := by
  unfold brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
lemma brk_sumr {n ι : Type*} [Fintype n] [DecidableEq n] (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) : brk B (∑ i ∈ s, A i) = ∑ i ∈ s, brk B (A i) := by
  unfold brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
theorem I_7_proof : I_7 := by
  intro L nz hE h4 σ δ hσ hδ
  have hN := (Nn_pos (L := L)); have hN' := hN.ne'
  have eG := eσ_G hσ h4
  have hexc : -(4 * Nn L * Gc σ (e1 L false)) - EX L ≤ δ * Nn L := by
    unfold exc at hδ; rw [exHX hσ h4, Complex.ofReal_re, div_le_iff₀ hN] at hδ; exact hδ
  have gq : ∀ q : Site L, gam q = (Real.cos (pdot q (e1 L false)) + Real.cos (pdot q (e1 L true))) / 2 := fun q => by unfold gam; rw [cos_pj, cos_pj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := inv_G hσ (0 : Site L)
    have c0 : ∀ q : Site L, Real.cos (pdot q 0) = 1 := fun q => by rw [cos_chi, chi_zero]; rfl
    simp only [c0, one_mul, G_zero hσ] at this; rw [this]; field_simp
  · have a := inv_G hσ (e1 L false); have b := inv_G hσ (e1 L true); rw [G_e hσ] at b
    have : ∑ q, gam q * vq σ q = Nn L * Gc σ (e1 L false) := by
      have : ∀ q, gam q * vq σ q = (Real.cos (pdot q (e1 L false)) * vq σ q + Real.cos (pdot q (e1 L true)) * vq σ q) / 2 := fun q => by rw [gq]; ring
      simp only [this]; rw [← Finset.sum_div, Finset.sum_add_distrib, a, b]; ring
    rw [this, eG]; field_simp
  · intro q
    rw [bpbp, ex_sum']; simp only [ex_sum', ex_smul', exbb hσ]
    have e : ∀ x y : Site L, star (((Nn L)⁻¹ : ℂ) * conj (chi q x)) * (((Nn L)⁻¹ : ℂ) * conj (chi q y)) * ((2 * Gc σ (y - x) : ℝ) : ℂ)
        = (((Nn L)⁻¹ * (Nn L)⁻¹ : ℝ) : ℂ) * (conj (chi q (y - x)) * ((2 * Gc σ (y - x) : ℝ) : ℂ)) := by
      intro x y
      have : conj (chi q (y - x)) = chi q x * conj (chi q y) := by rw [chi_conj, chi_conj, ← chi_add]; congr 1; ring
      rw [this]; simp only [star_mul', Complex.star_def, Complex.conj_conj, ← Complex.ofReal_inv, Complex.conj_ofReal]; push_cast; ring
    simp only [e]
    have e2 : ∀ x : Site L, ∑ y : Site L, (((Nn L)⁻¹ * (Nn L)⁻¹ : ℝ) : ℂ) * (conj (chi q (y - x)) * ((2 * Gc σ (y - x) : ℝ) : ℂ)) =
        ∑ r : Site L, (((Nn L)⁻¹ * (Nn L)⁻¹ : ℝ) : ℂ) * (conj (chi q r) * ((2 * Gc σ r : ℝ) : ℂ)) := fun x =>
      Equiv.sum_comp (Equiv.subRight x) fun r => (((Nn L)⁻¹ * (Nn L)⁻¹ : ℝ) : ℂ) * (conj (chi q r) * ((2 * Gc σ r : ℝ) : ℂ))
    simp only [e2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site, Complex.re_ofReal_mul, Complex.re_sum, vq_G, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.conj_re, ← cos_chi]; field_simp
  · intro q f hf
    have mc := mode_corr hf
    constructor
    · rw [Of_S]; unfold OO; rw [Finset.sum_mul, ex_sum', Complex.re_sum]
      have : ∀ x : Site L, (ex σ ((f x : ℂ) • S1 x * ∑ y, (f y : ℂ) • S1 y)).re = ∑ r, f x * f (x + r) * Gc σ r := by
        intro x; rw [Finset.mul_sum, ex_sum', Complex.re_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_mul_smul_comm, ex_smul', ex11G hσ]; simp only [Equiv.coe_addLeft, add_sub_cancel_left]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [this]; rw [Finset.sum_comm, vq_G]
      exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul, mc]
    · have lin : brk (Of f) (brk (HX L) (Of f)) = ∑ e : Link L, brk (OO f) (brk (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) (OO f)) := by
        rw [Of_S, HX_S h4, brk_suml, brk_sumr]
      have z1 : ∀ e : Link L, (ex σ (S3 e.fst * S3 e.snd)).re = zσ σ := fun e => by
        unfold S3; rw [ex_edge hσ]; unfold zσ; rw [s3_S, s3_S]; rfl
      rw [lin, ex_sum', Complex.re_sum]
      have t : ∀ e : Link L, (ex σ (brk (OO f) (brk (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) (OO f)))).re =
          (f e.fst^2 + f e.snd^2) * Gc σ (e1 L false) - 2 * (f e.fst * f e.snd) * zσ σ := by
        intro e; rw [dbl, ex_sub', ex_smul', ex_smul', Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, z1, ex22 hσ, ex11G hσ,
          show e.snd - e.fst = e1 L e.2 by simp [Link.fst, Link.snd], G_e hσ, Complex.ofReal_re]
      simp only [t]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have n1 : ∑ x, f x * f x = 1 := by have := mc 0; simp only [add_zero] at this; rw [this, cos_chi, chi_zero]; rfl
      have s1 : ∑ e : Link L, (f e.fst^2 + f e.snd^2) = 4 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have : ∀ j : Bool, ∑ x : Site L, (f (Link.fst (x, j))^2 + f (Link.snd (x, j))^2) = 2 := by
          intro j; rw [Finset.sum_add_distrib]
          have a : ∑ x : Site L, f (Link.fst (x, j))^2 = 1 := by rw [← n1]; exact Finset.sum_congr rfl fun x _ => by show f x ^ 2 = _; ring
          have b : ∑ x : Site L, f (Link.snd (x, j))^2 = 1 := by
            rw [← n1]; rw [← Equiv.sum_comp (Equiv.addRight (e1 L j)) (fun x => f x * f x)]; exact Finset.sum_congr rfl fun x _ => by show f (x + e1 L j) ^ 2 = f (x + e1 L j) * f (x + e1 L j); ring
          rw [a, b]; norm_num
        simp only [this]; simp; norm_num
      have s2 : ∑ e : Link L, f e.fst * f e.snd = 2 * gam q := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, gq]
        have : ∀ j : Bool, ∑ x : Site L, f (Link.fst (x, j)) * f (Link.snd (x, j)) = Real.cos (pdot q (e1 L j)) := fun j => mc (e1 L j)
        rw [this, this]; ring
      rw [s1, s2, eG]; ring
  · have := EX_le (L := L) h4; rw [eG]
    have : 1/2 * Nn L ≤ (4 * Gc σ (e1 L false) + δ) * Nn L := by nlinarith
    have := le_of_mul_le_mul_right this hN; linarith
  · rw [eG]
    have h := ex_self_nonneg hσ.st (S1 0 - S1 (e1 L false))
    rw [conjTranspose_sub, show (S1 (0:Site L))ᴴ = S1 0 from S1h _, show (S1 (e1 L false))ᴴ = S1 (e1 L false) from S1h _, sub_mul, mul_sub, mul_sub, s1sq, s1sq, S1c (e1 L false) 0,
      ex_sub', ex_sub', ex_sub', ex_smul', ex_one hσ.st, ex11G hσ, sub_zero] at h
    simp at h; linarith
  · rw [eG, abs_le]
    have r1 := rot_edge hσ h4 (fun _ => true) 1 (fun e => by simp)
    have r2 := rot_edge hσ h4 pari (-1) (fun e => by rw [pari_e hE]; cases pari e.fst <;> simp)
    have a1 : (2 * zσ σ) * Nn L ≤ (2 * Gc σ (e1 L false) + δ) * Nn L := by nlinarith
    have a2 : (-2 * zσ σ) * Nn L ≤ (2 * Gc σ (e1 L false) + δ) * Nn L := by nlinarith
    have b1 := le_of_mul_le_mul_right a1 hN; have b2 := le_of_mul_le_mul_right a2 hN
    constructor <;> linarith
  · intro y hy
    have pe : perp y = HI.sq L true false true y := by simp [perp, HI.sq]
    have : ∑ q, Zy y q * vq σ q = Nn L * Gc σ y := by
      have : ∀ q, Zy y q * vq σ q = (Real.cos (pdot q y) * vq σ q + Real.cos (pdot q (perp y)) * vq σ q) / 2 := fun q => by unfold Zy; ring
      simp only [this]; rw [← Finset.sum_div, Finset.sum_add_distrib, inv_G hσ, inv_G hσ, pe, G_sq hσ]; ring
    rw [this, exbb hσ, Complex.ofReal_re, sub_zero]; field_simp; ring
end St
#print axioms I_7_proof
end FH.HX
