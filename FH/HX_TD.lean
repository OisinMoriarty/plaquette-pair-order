/-
FH.HX_TD: translation and charge characters of spin operators, orthogonality in invariant states, and sums `∑ c_i X_i ⊗ Y_i` in the doubled Gibbs state.
-/
import FH.HX_TC
import FH.HR_All

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section char
variable {L : ℕ} [NeZero L]
/-- translation by `a` -/
def eT (a : Site L) : Spin L ≃ Spin L := (pE (Equiv.addRight a)).symm
/-- `X` has momentum character `q` -/
def Mom (q : Site L) (X : SOp L) : Prop := ∀ a, X.submatrix (eT a) (eT a) = conj (chi q a) • X
/-- `X` changes the charge by `k` -/
def Chg (k : ℤ) (X : SOp L) : Prop := brk (nS L) X = (k:ℂ) • X
lemma Mom.mul {q q' : Site L} {X Y : SOp L} (h : Mom q X) (h' : Mom q' Y) : Mom (q + q') (X * Y) := fun a => by
  rw [sub_mul', h, h', smul_mul_smul_comm, ← map_mul, ← chi_add']
lemma chi_negl (q x : Site L) : chi (-q) x = conj (chi q x) := by
  rw [chi_conj, chi_om, chi_om]; congr 1; unfold dt; simp only [Prod.fst_neg, Prod.snd_neg]; ring
lemma Mom.star {q : Site L} {X : SOp L} (h : Mom q X) : Mom (-q) Xᴴ := fun a => by
  have := congrArg conjTranspose (h a); rw [conjTranspose_smul] at this
  rw [chi_negl]; exact this
lemma Mom.smul {q : Site L} {X : SOp L} (h : Mom q X) (z : ℂ) : Mom q (z • X) := fun a => by
  rw [show (z • X).submatrix (eT a) (eT a) = z • X.submatrix (eT a) (eT a) from rfl, h, smul_comm]
lemma Mom.sub {q : Site L} {X Y : SOp L} (h : Mom q X) (h' : Mom q Y) : Mom q (X - Y) := fun a => by
  rw [show (X - Y).submatrix (eT a) (eT a) = X.submatrix (eT a) (eT a) - Y.submatrix (eT a) (eT a) from rfl, h, h', smul_sub]
lemma tr_subm (e : Spin L ≃ Spin L) (X : SOp L) : (X.submatrix e e).trace = X.trace := Equiv.sum_comp e fun s => X s s
lemma Mom.tr {q : Site L} {X : SOp L} (h : Mom q X) (hq : q ≠ 0) : X.trace = 0 := by
  by_contra hne
  refine hq (chi_sep fun a => ?_)
  have := congrArg Matrix.trace (h a); rw [tr_subm, trace_smul, smul_eq_mul] at this
  have : conj (chi q a) = 1 := by
    have t : (conj (chi q a) - 1) * X.trace = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
    rcases mul_eq_zero.mp t with t | t
    · exact sub_eq_zero.mp t
    · exact absurd t hne
  have := congrArg conj this; rw [Complex.conj_conj, map_one] at this
  rw [this, chi_symm, chi_zero]
lemma Chg.mul {k k' : ℤ} {X Y : SOp L} (h : Chg k X) (h' : Chg k' Y) : Chg (k + k') (X * Y) := by
  unfold Chg at *; rw [brk_mul', h, h', smul_mul_assoc, mul_smul_comm, ← add_smul]; push_cast; rfl
lemma Chg.star {k : ℤ} {X : SOp L} (h : Chg k X) : Chg (-k) Xᴴ := by
  unfold Chg at *; have := congrArg conjTranspose h
  unfold brk at *; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, show (nS L)ᴴ = nS L from nS_he, conjTranspose_smul] at this
  rw [← neg_sub, this, ← neg_smul]; congr 1; simp
lemma Chg.smul {k : ℤ} {X : SOp L} (h : Chg k X) (z : ℂ) : Chg k (z • X) := by unfold Chg at *; rw [brk_smul', h, smul_comm]
lemma Chg.sub {k : ℤ} {X Y : SOp L} (h : Chg k X) (h' : Chg k Y) : Chg k (X - Y) := by
  unfold Chg at *; rw [smul_sub, ← h, ← h']; unfold brk; rw [mul_sub, sub_mul]; abel
lemma Chg.sum {ι : Type*} (s : Finset ι) {k : ℤ} {X : ι → SOp L} (h : ∀ i, Chg k (X i)) : Chg k (∑ i ∈ s, X i) := by
  unfold Chg at *; rw [brk_sumr, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => h i
lemma Chg.tr {k : ℤ} {X : SOp L} (h : Chg k X) (hk : k ≠ 0) : X.trace = 0 := by
  have := congrArg Matrix.trace h; unfold brk at this
  rw [trace_sub, trace_mul_comm, sub_self, trace_smul, smul_eq_mul] at this
  rcases mul_eq_zero.mp this.symm with t | t
  · exact absurd (by exact_mod_cast t) hk
  · exact t
lemma chg0 {X : SOp L} : Chg 0 X ↔ nS L * X = X * nS L := by unfold Chg brk; rw [Int.cast_zero, zero_smul, sub_eq_zero]
lemma bS_chg (x : Site L) : Chg (-1) (bS L x) := by
  unfold Chg brk; rw [nS_diag]; ext s t
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : bS L x s t = 0
  · rw [h]; simp
  · rw [bS_occ h]; push_cast; ring
lemma bS_mom (x a : Site L) : (bS L x).submatrix (eT a) (eT a) = bS L (x - a) := by
  unfold eT; rw [bS_pE]; congr 1; rw [sub_eq_add_neg]; rfl
lemma nx_mom (x a : Site L) : (nx x : SOp L).submatrix (eT a) (eT a) = nx (x - a) := by
  unfold nx; rw [sub_mul', ← sub_star, bS_mom]
lemma subm_sum {ι : Type*} (s : Finset ι) (F : ι → SOp L) (e : Spin L ≃ Spin L) : (∑ i ∈ s, F i).submatrix e e = ∑ i ∈ s, (F i).submatrix e e := by
  ext i j; simp [Matrix.sum_apply]
lemma four_mom (q : Site L) (F : Site L → SOp L) (h : ∀ x a, (F x).submatrix (eT a) (eT a) = F (x - a)) : Mom q (((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi q x) • F x) := by
  refine Mom.smul (fun a => ?_) _
  rw [subm_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  show conj (chi q (x + a)) • (F (x + a)).submatrix (eT a) (eT a) = _
  rw [h, add_sub_cancel_right, chi_add, map_mul, smul_smul, mul_comm]
lemma bp_mom (q : Site L) : Mom q (bp (bS L) q) := four_mom q _ bS_mom
lemma nq_mom (q : Site L) : Mom q (nq q : SOp L) := four_mom q _ nx_mom
lemma bp_chg (q : Site L) : Chg (-1) (bp (bS L) q) := (Chg.sum _ fun x => (bS_chg x).smul _).smul _
lemma nx_chg (x : Site L) : Chg 0 (nx x : SOp L) := by have := (bS_chg x).star.mul (bS_chg (L := L) x); simpa using this
lemma nq_chg (q : Site L) : Chg 0 (nq q : SOp L) := (Chg.sum _ fun x => (nx_chg x).smul _).smul _
lemma mom0_iff {X : SOp L} : Mom 0 X ↔ ∀ a, X.submatrix (eT a) (eT a) = X := by
  unfold Mom; refine forall_congr' fun a => ?_
  rw [chi_symm, chi_zero, map_one, one_smul]
lemma nS_mom : Mom 0 (nS L) := mom0_iff.mpr fun a => by
  rw [nS_nx, subm_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  exact Finset.sum_congr rfl fun x _ => by show (nx (x + a)).submatrix _ _ = _; rw [nx_mom, add_sub_cancel_right]
lemma HX_mom : Mom 0 (HX L) := mom0_iff.mpr fun a => by
  rw [HX_he, subm_sum, ← Equiv.sum_comp (shiftL a)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have b1 : ∀ x : Site L, (bS L (x + a)).submatrix (eT a) (eT a) = bS L x := fun x => by rw [bS_mom, add_sub_cancel_right]
  have f1 : (shiftL a e).fst = e.fst + a := rfl
  have f2 : (shiftL a e).snd = e.snd + a := by show e.1 + a + e1 L e.2 = e.1 + e1 L e.2 + a; abel
  unfold he; rw [f1, f2]
  show -((1/2:ℂ) • (((bS L (e.fst + a))ᴴ * bS L (e.snd + a)).submatrix (eT a) (eT a) + ((bS L (e.snd + a))ᴴ * bS L (e.fst + a)).submatrix (eT a) (eT a))) = _
  rw [sub_mul', sub_mul', ← sub_star, ← sub_star, b1, b1]
lemma Hm_mom (μ : ℝ) : Mom 0 (Hm L μ) := HX_mom.sub (nS_mom.smul _)
lemma Hm_chg (μ : ℝ) : Chg 0 (Hm L μ) := by
  refine Chg.sub (chg0.mpr HX_nS.symm) (Chg.smul (chg0.mpr rfl) _)
/-- permutation matrices -/
lemma fcal_mom {X : SOp L} (hX : Herm X) (h : Mom 0 X) (f : ℝ → ℂ) : Mom 0 (HI.fcal X f) := mom0_iff.mpr fun a => by
  let U : SOp L := (1 : SOp L).submatrix (eT a) id
  have uX : ∀ Y : SOp L, U * Y = Y.submatrix (eT a) id := fun Y => by
    ext s t; show ∑ u, (1 : SOp L) (eT a s) u * Y u t = Y (eT a s) t
    rw [Finset.sum_eq_single (eT a s)]
    · rw [one_apply_eq, one_mul]
    · intro u _ h1; rw [one_apply_ne (Ne.symm h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have Xu : ∀ Y : SOp L, Y * U = Y.submatrix id (eT a).symm := fun Y => by
    ext s t; show ∑ u, Y s u * (1 : SOp L) (eT a u) t = Y s ((eT a).symm t)
    rw [Finset.sum_eq_single ((eT a).symm t)]
    · rw [Equiv.apply_symm_apply, one_apply_eq, mul_one]
    · intro u _ h1; rw [one_apply, if_neg (fun e => h1 (by rw [← e, Equiv.symm_apply_apply])), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have c : ∀ Y : SOp L, Y.submatrix (eT a) (eT a) = Y ↔ U * Y = Y * U := fun Y => by
    rw [uX, Xu]; constructor
    · intro e; ext s t; have := congrFun (congrFun e s) ((eT a).symm t); simpa using this
    · intro e; ext s t; have := congrFun (congrFun e s) (eT a t); simpa using this
  rw [c]; exact (fcal_comm hX f (B := U) ((c X).mp (mom0_iff.mp h a)).symm).symm
lemma fcal_chg {X : SOp L} (hX : Herm X) (h : Chg 0 X) (f : ℝ → ℂ) : Chg 0 (HI.fcal X f) := chg0.mpr (fcal_comm hX f (chg0.mp h).symm).symm
/-- `g(P)` -/
def gP (L : ℕ) [NeZero L] (g : ℝ → ℝ) : SOp L := HI.fcal (Pop (bS L)) fun t => (g t : ℂ)
lemma gP_fn (g : ℝ → ℝ) : gP L g = fnP (bp (bS L) 0) g := rfl
lemma Pop_h : Herm (Pop (bS L)) := P_he (bp (bS L) 0)
lemma Pop_mom : Mom 0 (Pop (bS L)) := by
  have := (bp_mom (L := L) 0).star.mul (bp_mom 0); rw [neg_zero, zero_add] at this; exact this
lemma Pop_chg : Chg 0 (Pop (bS L)) := by
  have := (bp_chg (L := L) 0).star.mul (bp_chg 0); rw [neg_neg, add_neg_cancel] at this; exact this
lemma gP_mom (g : ℝ → ℝ) : Mom 0 (gP L g) := fcal_mom Pop_h Pop_mom _
lemma gP_chg (g : ℝ → ℝ) : Chg 0 (gP L g) := fcal_chg Pop_h Pop_chg _
lemma rG_mom (β μ : ℝ) : Mom 0 (rG β (Hm L μ)) := (fcal_mom (Hm_h μ) (Hm_mom μ) _).smul _
lemma rG_chg (β μ : ℝ) : Chg 0 (rG β (Hm L μ)) := (fcal_chg (Hm_h μ) (Hm_chg μ) _).smul _
/-- different characters are orthogonal -/
lemma ex_mom {ρ X : SOp L} {q : Site L} (hρ : Mom 0 ρ) (h : Mom q X) (hq : q ≠ 0) : ex ρ X = 0 := by
  unfold ex; exact (hρ.mul h).tr (by rwa [zero_add])
lemma ex_chg {ρ X : SOp L} {k : ℤ} (hρ : Chg 0 ρ) (h : Chg k X) (hk : k ≠ 0) : ex ρ X = 0 := by
  unfold ex; exact (hρ.mul h).tr (by rwa [zero_add])
end char

/-! ## Two copies -/
section two
variable {n : Type} [Fintype n] [DecidableEq n]
lemma opN_kl (A : Matrix n n ℂ) : opN (A ⊗ₖ (1 : Matrix n n ℂ)) ≤ opN A := by
  refine opN_le (opN_nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (opN_nonneg _) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let w : Vec n := WithLp.toLp 2 fun i => v (i, j)
  have e : ∀ i, act (A ⊗ₖ (1 : Matrix n n ℂ)) v (i, j) = act A w i := fun i => by
    rw [act_apply, act_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j] <;> simp (config := {contextual := true}) [kroneckerMap_apply, one_apply, w]
    intro b h1 h2; exact absurd h2.symm h1
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le A w) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simp only [e]; exact h
lemma opN_kr (A : Matrix n n ℂ) : opN ((1 : Matrix n n ℂ) ⊗ₖ A) ≤ opN A := by
  refine opN_le (opN_nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (opN_nonneg _) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let w : Vec n := WithLp.toLp 2 fun i => v (j, i)
  have e : ∀ i, act ((1 : Matrix n n ℂ) ⊗ₖ A) v (j, i) = act A w i := fun i => by
    rw [act_apply, act_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j] <;> simp (config := {contextual := true}) [kroneckerMap_apply, one_apply, w]
    intro b h1 h2; exact absurd h2.symm h1
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le A w) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simp only [e]; exact h
lemma opN_kron (A B : Matrix n n ℂ) : opN (A ⊗ₖ B) ≤ opN A * opN B := by
  have : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) := by rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [this]; exact (opN_mul _ _).trans (mul_le_mul (opN_kl A) (opN_kr B) (opN_nonneg _) (opN_nonneg _))
lemma two_he {H : Matrix n n ℂ} (hH : Herm H) : Herm (two H) := two_herm hH
lemma brk_two (H A B : Matrix n n ℂ) : brk (two H) (A ⊗ₖ B) = brk H A ⊗ₖ B + A ⊗ₖ brk H B := by
  unfold brk
  rw [show two H = H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H from rfl, add_mul, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring
variable {ι : Type} [Fintype ι] {H : Matrix n n ℂ} {β : ℝ} {X Y : ι → Matrix n n ℂ}
/-- `∑ c_i X_i ⊗ Y_i` -/
def fam (X Y : ι → Matrix n n ℂ) (c : ι → ℂ) : Matrix (n × n) (n × n) ℂ := ∑ i, c i • (X i ⊗ₖ Y i)
lemma gib_sum {m κ : Type*} [Fintype m] [DecidableEq m] (β : ℝ) (H : Matrix m m ℂ) (s : Finset κ) (A : κ → Matrix m m ℂ) : HI.gib β H (∑ i ∈ s, A i) = ∑ i ∈ s, HI.gib β H (A i) := by
  unfold HI.gib; rw [Finset.mul_sum, trace_sum, Finset.sum_div]
lemma gib_add' {m : Type*} [Fintype m] [DecidableEq m] (β : ℝ) (H A B : Matrix m m ℂ) : HI.gib β H (A + B) = HI.gib β H A + HI.gib β H B := by unfold HI.gib; rw [mul_add, trace_add, add_div]
lemma gib_smul' {m : Type*} [Fintype m] [DecidableEq m] (β : ℝ) (H A : Matrix m m ℂ) (z : ℂ) : HI.gib β H (z • A) = z * HI.gib β H A := by unfold HI.gib; rw [mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]
theorem fam_ip (hH : Herm H) (o : ∀ i j, i ≠ j → HI.gib β H ((X i)ᴴ * X j) = 0) (c e : ι → ℂ) :
    HI.gib β (two H) ((fam X Y c)ᴴ * fam X Y e) = ∑ i, conj (c i) * e i * (HI.gib β H ((X i)ᴴ * X i) * HI.gib β H ((Y i)ᴴ * Y i)) := by
  classical
  unfold fam; rw [conjTranspose_sum, Finset.sum_mul, gib_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, gib_sum, Finset.sum_eq_single i]
  · rw [conjTranspose_smul, smul_mul_smul_comm, gib_smul', conjTranspose_kronecker, ← mul_kronecker_mul, gib_two hH]; rfl
  · intro j _ hj; rw [conjTranspose_smul, smul_mul_smul_comm, gib_smul', conjTranspose_kronecker, ← mul_kronecker_mul, gib_two hH, o i j (Ne.symm hj), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem fam_E (hH : Herm H) (o : ∀ i j, i ≠ j → HI.gib β H ((X i)ᴴ * X j) = 0) (o' : ∀ i j, i ≠ j → HI.gib β H ((X i)ᴴ * brk H (X j)) = 0) (c : ι → ℂ) :
    HI.gib β (two H) ((fam X Y c)ᴴ * brk (two H) (fam X Y c)) = ∑ i, conj (c i) * c i * (HI.gib β H ((X i)ᴴ * brk H (X i)) * HI.gib β H ((Y i)ᴴ * Y i) + HI.gib β H ((X i)ᴴ * X i) * HI.gib β H ((Y i)ᴴ * brk H (Y i))) := by
  classical
  have b : brk (two H) (fam X Y c) = ∑ j, c j • (brk H (X j) ⊗ₖ Y j + X j ⊗ₖ brk H (Y j)) := by
    unfold fam; rw [brk_sumr]; exact Finset.sum_congr rfl fun j _ => by rw [brk_smul', brk_two]
  rw [b]; unfold fam; rw [conjTranspose_sum, Finset.sum_mul, gib_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t : ∀ j, HI.gib β (two H) ((c i • X i ⊗ₖ Y i)ᴴ * c j • (brk H (X j) ⊗ₖ Y j + X j ⊗ₖ brk H (Y j))) = conj (c i) * c j * (HI.gib β H ((X i)ᴴ * brk H (X j)) * HI.gib β H ((Y i)ᴴ * Y j) + HI.gib β H ((X i)ᴴ * X j) * HI.gib β H ((Y i)ᴴ * brk H (Y j))) := fun j => by
    rw [conjTranspose_smul, smul_mul_smul_comm, gib_smul', mul_add, gib_add', conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, gib_two hH, gib_two hH]; rfl
  rw [Finset.mul_sum, gib_sum, Finset.sum_eq_single i]
  · exact t i
  · intro j _ hj; rw [t, o i j (Ne.symm hj), o' i j (Ne.symm hj)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h
end two
end FH.HX
#print axioms FH.HX.fam_E
#print axioms FH.HX.fam_ip
#print axioms FH.HX.gP_mom
