/- FH.U_I13: copy of FH.HX_I13 (proof of Lemma I.13) in its own namespace, because `FH.HX.r2` is also declared in FH.HX_I7. -/
/-
FH.HX_I13: Lemma I.13 (symmetric count adjustment) proved from I.3: `I_13_proof`.
-/
import FH.HR_I3
import FH.HX_I6

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX13
open FH.HI FH.HR FH.HX

section Gen
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
lemma ex_addl (ρ ρ' A : Matrix n n ℂ) : ex (ρ + ρ') A = ex ρ A + ex ρ' A := by unfold ex; rw [add_mul, trace_add]
lemma ex_smull (c : ℂ) (ρ A : Matrix n n ℂ) : ex (c • ρ) A = c * ex ρ A := by unfold ex; rw [smul_mul_assoc, trace_smul, smul_eq_mul]
lemma ex_suml {ι : Type*} (s : Finset ι) (ρ : ι → Matrix n n ℂ) (A : Matrix n n ℂ) : ex (∑ i ∈ s, ρ i) A = ∑ i ∈ s, ex (ρ i) A := by
  unfold ex; rw [Finset.sum_mul, trace_sum]
lemma ex_entry (ρ A : Matrix n n ℂ) : ex ρ A = ∑ s, ∑ s', ρ s s' * A s' s := by unfold ex; rw [trace]; exact Finset.sum_congr rfl fun s _ => by rw [diag_apply, mul_apply]
lemma ex_sub_eq (e : m ≃ n) (ρ : Matrix n n ℂ) (A : Matrix m m ℂ) : ex (ρ.submatrix e e) A = ex ρ (A.submatrix e.symm e.symm) := by
  rw [ex_entry, ex_entry, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun s' _ => by simp
lemma sub_star (e : m ≃ n) (A : Matrix n n ℂ) : (A.submatrix e e)ᴴ = Aᴴ.submatrix e e := rfl
lemma sub_mul' (e : m ≃ n) (A B : Matrix n n ℂ) : (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := (submatrix_mul_equiv A B e e e).symm
lemma ev_entry (v : Vec n) (A : Matrix n n ℂ) : ev v A = ∑ s, ∑ s', conj (v s) * A s s' * v s' := by
  unfold ev; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [act_apply, RCLike.inner_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun s' _ => by ring
lemma st_sub (e : m ≃ n) {ρ : Matrix n n ℂ} (h : IsState ρ) : IsState (ρ.submatrix e e) := by
  refine ⟨?_, fun v => ?_, ?_⟩
  · unfold Herm; rw [sub_star, show ρᴴ = ρ from h.herm]
  · have := h.pos (WithLp.toLp 2 fun i => v (e.symm i))
    rw [ev_entry] at this ⊢
    rw [← Equiv.sum_comp e] at this
    convert this using 3 with s
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun s' _ => ?_
    show _ = conj (v (e.symm (e s))) * ρ (e s) (e s') * v (e.symm (e s')); rw [e.symm_apply_apply, e.symm_apply_apply]; rfl
  · rw [← h.tr]; unfold trace; exact Equiv.sum_comp e fun i => ρ i i
def cjm (ρ : Matrix n n ℂ) : Matrix n n ℂ := fun s s' => conj (ρ s s')
lemma st_cj {ρ : Matrix n n ℂ} (h : IsState ρ) : IsState (cjm ρ) := by
  refine ⟨?_, fun v => ?_, ?_⟩
  · unfold Herm; ext s s'; have := congrFun (congrFun h.herm s) s'
    rw [conjTranspose_apply] at this ⊢; unfold cjm; rw [← this]; rfl
  · have := h.pos (WithLp.toLp 2 fun i => conj (v i))
    rw [ev_entry] at this ⊢
    have e : ∑ s, ∑ s', conj (v s) * cjm ρ s s' * v s' = conj (∑ s, ∑ s', conj ((WithLp.toLp 2 fun i => conj (v i) : Vec n) s) * ρ s s' * (WithLp.toLp 2 fun i => conj (v i) : Vec n) s') := by
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun s' _ => ?_
      show _ = conj (conj (conj (v s)) * ρ s s' * conj (v s')); rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]; rfl
    rw [e, Complex.conj_re]; exact this
  · have : (cjm ρ).trace = conj ρ.trace := by unfold trace; rw [map_sum]; rfl
    rw [this, h.tr, map_one]
lemma st_mix {ι : Type*} [Fintype ι] [Nonempty ι] (ρ : ι → Matrix n n ℂ) (h : ∀ i, IsState (ρ i)) :
    IsState (((Fintype.card ι : ℝ) : ℂ)⁻¹ • ∑ i, ρ i) := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [← Complex.ofReal_inv]
  refine ⟨Herm.rsmul (Herm.sum _ fun i => (h i).herm) _, fun v => ?_, ?_⟩
  · rw [ev_smul, ev_sum, Complex.re_ofReal_mul, Complex.re_sum]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun i _ => (h i).pos v)
  · rw [trace_smul, trace_sum, Finset.sum_congr rfl fun i _ => (h i).tr, Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hc.ne')
lemma st_half {ρ ρ' : Matrix n n ℂ} (h : IsState ρ) (h' : IsState ρ') : IsState ((1/2:ℂ) • (ρ + ρ')) := by
  have := st_mix (fun b : Bool => if b then ρ else ρ') (fun b => by cases b; exacts [h', h])
  rw [Fintype.sum_bool, Fintype.card_bool] at this; simpa using this
def blk (f : n → ℕ) (ρ : Matrix n n ℂ) : Matrix n n ℂ := fun s s' => if f s = f s' then ρ s s' else 0
lemma st_blk (f : n → ℕ) {ρ : Matrix n n ℂ} (h : IsState ρ) : IsState (blk f ρ) := by
  refine ⟨?_, fun v => ?_, ?_⟩
  · unfold Herm; ext s s'; have := congrFun (congrFun h.herm s) s'
    rw [conjTranspose_apply] at this ⊢; unfold blk; rw [← this]
    by_cases e : f s = f s'
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e), star_zero]
  · have key : ev v (blk f ρ) = ∑ k ∈ Finset.univ.image f, ev (WithLp.toLp 2 fun s => if f s = k then v s else 0) ρ := by
      simp only [ev_entry]
      symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ => ?_
      show ∑ k ∈ Finset.univ.image f, conj (if f s = k then v s else 0) * ρ s s' * (if f s' = k then v s' else 0) = _
      rw [Finset.sum_eq_single (f s)]
      · unfold blk; simp only [if_true]
        by_cases e : f s = f s'
        · rw [if_pos e, if_pos e.symm]
        · rw [if_neg e, if_neg (Ne.symm e), mul_zero, mul_zero, zero_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
    rw [key, Complex.re_sum]; exact Finset.sum_nonneg fun k _ => h.pos _
  · rw [← h.tr]; unfold trace; exact Finset.sum_congr rfl fun s _ => by simp [blk]
end Gen

section Sp
variable {L : ℕ} [NeZero L]
/-- `ρ(b_x† b_y)` -/
def T2 (ρ : SOp L) (x y : Site L) : ℂ := ex ρ ((bS L x)ᴴ * bS L y)
def pE (g : Site L ≃ Site L) : Spin L ≃ Spin L := ⟨fun s x => s (g x), fun s x => s (g.symm x), fun s => by funext x; simp, fun s => by funext x; simp⟩
lemma permS_eq (g : Site L ≃ Site L) (ρ : SOp L) : permS g ρ = ρ.submatrix (pE g) (pE g) := rfl
def fE : Spin L ≃ Spin L := ⟨flipS, flipS, fun s => by funext x; simp [flipS], fun s => by funext x; simp [flipS]⟩
def flp (ρ : SOp L) : SOp L := ρ.submatrix fE fE
lemma bS_pE (g : Site L ≃ Site L) (x : Site L) : (bS L x).submatrix (pE g).symm (pE g).symm = bS L (g.symm x) := by
  ext s s'; rw [submatrix_apply]; unfold bS; rw [emb_ap, emb_ap]
  have : (∀ y, y ≠ x → (pE g).symm s y = (pE g).symm s' y) ↔ ∀ y, y ≠ g.symm x → s y = s' y := by
    constructor
    · intro h y hy; have := h (g y) (fun e => hy (by rw [← e]; simp)); simpa [pE] using this
    · intro h y hy; exact h (g.symm y) (fun e => hy (g.symm.injective e))
  simp only [this]; rfl
lemma bS_fE (x : Site L) : (bS L x).submatrix fE.symm fE.symm = (bS L x)ᴴ := by
  ext s s'; rw [submatrix_apply, conjTranspose_apply]; unfold bS; rw [emb_ap, emb_ap]
  have : (∀ y, y ≠ x → fE.symm s y = fE.symm s' y) ↔ ∀ y, y ≠ x → s' y = s y :=
    ⟨fun h y hy => by have := h y hy; simpa [fE, flipS, eq_comm] using this, fun h y hy => by simp [fE, flipS, h y hy]⟩
  simp only [this]
  have e1 : ∀ s : Spin L, fE.symm s x = !s x := fun _ => rfl
  rw [e1, e1]
  by_cases h : ∀ y, y ≠ x → s' y = s y
  · rw [if_pos h, if_pos h]; cases s x <;> cases s' x <;> simp
  · rw [if_neg h, if_neg h]; simp
lemma T2_perm (g : Site L ≃ Site L) (ρ : SOp L) (x y : Site L) : T2 (permS g ρ) x y = T2 ρ (g.symm x) (g.symm y) := by
  unfold T2; rw [permS_eq, ex_sub_eq, sub_mul', ← bS_pE g x, ← bS_pE g y]; rfl
lemma bS_real (x : Site L) (s s' : Spin L) : conj (bS L x s s') = bS L x s s' := by unfold bS; rw [emb_ap]; split_ifs <;> simp
lemma T2_cj (ρ : SOp L) (x y : Site L) : T2 (cjm ρ) x y = conj (T2 ρ x y) := by
  unfold T2; rw [ex_entry, ex_entry, map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun s' _ => ?_
  rw [map_mul]; congr 1; rw [mul_apply, map_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, conjTranspose_apply, Complex.star_def, bS_real, bS_real, bS_real]
lemma T2_herm {ρ : SOp L} (h : Herm ρ) (x y : Site L) : T2 ρ y x = conj (T2 ρ x y) := by
  unfold T2 ex; rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, show ρᴴ = ρ from h, trace_mul_comm]
lemma bS_occ {x : Site L} {u s : Spin L} (h : bS L x u s ≠ 0) : occ s = occ u + 1 := by
  unfold bS at h; rw [emb_ap] at h; split_ifs at h with h1 h2
  · unfold occ
    have : (Finset.univ.filter fun y => s y = true) = insert x (Finset.univ.filter fun y => u y = true) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hy : y = x
      · subst hy; simp [h2.2]
      · rw [h1 y hy]; simp [hy]
    rw [this, Finset.card_insert_of_notMem (by simp [h2.1])]
  · exact absurd rfl h
  · exact absurd rfl h
lemma T2_blk (ρ : SOp L) (x y : Site L) : T2 (blk occ ρ) x y = T2 ρ x y := by
  unfold T2; rw [ex_entry, ex_entry]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  unfold blk; split_ifs with e
  · rfl
  · rw [zero_mul]; symm; apply mul_eq_zero_of_right; by_contra hc; apply e
    rw [mul_apply] at hc; obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have a := left_ne_zero_of_mul hu; have b := right_ne_zero_of_mul hu
    rw [conjTranspose_apply] at a; rw [bS_occ b, bS_occ (star_ne_zero.mp a)]
lemma occ_perm (g : Site L ≃ Site L) (s : Spin L) : occ (pE g s) = occ s := by
  unfold occ; refine Finset.card_bij (fun x _ => g x) (fun x hx => ?_) (fun _ _ _ _ h => g.injective h) (fun y hy => ⟨g.symm y, ?_, by simp⟩)
  · simpa [pE] using hx
  · simpa [pE] using hy
lemma occ_flip (s : Spin L) : occ (flipS s) + occ s = Fintype.card (Site L) := by
  unfold occ flipS; rw [← Finset.card_univ, ← Finset.card_union_of_disjoint]
  · congr 1; ext x; cases h : s x <;> simp [h]
  · rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; exact hx
lemma T2_flp {ρ : SOp L} (h : IsState ρ) (x y : Site L) : T2 (flp ρ) x y = if x = y then 1 - T2 ρ x x else T2 ρ y x := by
  unfold T2 flp; rw [ex_sub_eq, sub_mul', ← sub_star, bS_fE, bS_fE, conjTranspose_conjTranspose]
  split_ifs with e
  · subst e
    have : bS L x * (bS L x)ᴴ = 1 - (bS L x)ᴴ * bS L x := by
      unfold bS; rw [emb_star, emb_mul, emb_mul, eq_sub_iff_add_eq, ← emb_add, ← emb_one (S := Site L) (V := Bool) x]; congr 1
      ext a b; simp only [Matrix.add_apply, mul_apply, Fintype.sum_bool, conjTranspose_apply]; cases a <;> cases b <;> simp
    rw [this, ex_sub', ex_one h]
  · have : bS L x * (bS L y)ᴴ = (bS L y)ᴴ * bS L x := by unfold bS; rw [emb_star]; exact emb_comm e _ _
    rw [this]

/-! ## the group -/
def ivI (i : Bool × Bool × Bool) : Bool × Bool × Bool := if i.2.2 then (i.2.1, i.1, i.2.2) else i
lemma ivI_iv : Function.Involutive ivI := by unfold Function.Involutive; decide
def mlI (j i : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if j.2.2 then (xor j.1 i.2.1, xor j.2.1 i.1, !i.2.2) else (xor j.1 i.1, xor j.2.1 i.2.1, i.2.2)
lemma mlI_bij : ∀ j, Function.Bijective (mlI j) := by decide
def sqi (L : ℕ) (i : Bool × Bool × Bool) (x : Site L) : Site L := HI.sq L i.1 i.2.1 i.2.2 x
def sqe (L : ℕ) (i : Bool × Bool × Bool) : Site L ≃ Site L := sqE L i.1 i.2.1 i.2.2
lemma sqi_ml (j i : Bool × Bool × Bool) (x : Site L) : sqi L j (sqi L i x) = sqi L (mlI j i) x := by
  obtain ⟨a, b, c⟩ := j; obtain ⟨a', b', c'⟩ := i
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [sqi, mlI, HI.sq]
lemma sqe_symm (i : Bool × Bool × Bool) (x : Site L) : (sqe L i).symm x = sqi L (ivI i) x := by
  rw [Equiv.symm_apply_eq]; show _ = sqi L i _; obtain ⟨a, b, c⟩ := i
  cases a <;> cases b <;> cases c <;> simp [sqi, ivI, HI.sq]
lemma sqi_add (i : Bool × Bool × Bool) (x y : Site L) : sqi L i (x + y) = sqi L i x + sqi L i y := sq_add _ _ _ _ _
lemma sqi_neg (i : Bool × Bool × Bool) (x : Site L) : sqi L i (-x) = -sqi L i x := by
  obtain ⟨a, b, c⟩ := i; cases a <;> cases b <;> cases c <;> simp [sqi, HI.sq] <;> rfl
lemma sqi_sub (i : Bool × Bool × Bool) (x y : Site L) : sqi L i (x - y) = sqi L i x - sqi L i y := by rw [sub_eq_add_neg, sqi_add, sqi_neg, ← sub_eq_add_neg]
lemma sqi_zero (i : Bool × Bool × Bool) : sqi L i 0 = 0 := by obtain ⟨a, b, c⟩ := i; cases a <;> cases b <;> cases c <;> simp [sqi, HI.sq]
lemma sqi_ne (i : Bool × Bool × Bool) {x : Site L} (h : x ≠ 0) : sqi L i x ≠ 0 := fun e => h ((sqe L i).injective (show sqi L i x = sqi L i 0 by rw [e, sqi_zero]))
lemma sqi_dt (i : Bool × Bool × Bool) (p x : Site L) : dt p (sqi L i x) = dt (sqi L (ivI i) p) x := by
  obtain ⟨a, b, c⟩ := i; cases a <;> cases b <;> cases c <;> simp [sqi, ivI, HI.sq, dt] <;> ring
lemma sum_iv {M : Type*} [AddCommMonoid M] (F : Bool × Bool × Bool → M) : ∑ i, F (ivI i) = ∑ i, F i := Equiv.sum_comp (ivI_iv.toPerm) F
lemma abs_mom_neg (k : ZMod L) : |mom L (-k)| = |mom L k| := by
  have : |(rep L (-k) : ℝ)| = |(rep L k : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs]; congr 1
    unfold rep; rw [ZMod.neg_val]; have := ZMod.val_lt k
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first | (subst h1; simp at *) | skip
    all_goals rw [abs_eq_abs]; omega
  unfold mom; rw [abs_div, abs_mul, this, abs_div, abs_mul (2 * Real.pi)]
lemma pinf_sqi (i : Bool × Bool × Bool) (p : Site L) : pinf (sqi L i p) = pinf p := by
  have h := @abs_mom_neg L _
  obtain ⟨a, b, c⟩ := i; cases a <;> cases b <;> cases c <;> simp [sqi, HI.sq, pinf, pj, co, h, max_comm]

/-! ## masses from the correlation function -/
def wS (S : Site L → Prop) [DecidablePred S] (d : Site L) : ℂ := ((Nn L : ℂ))⁻¹ * ∑ p, if S p then conj (chi p d) else 0
lemma wS_sq (S : Site L → Prop) [DecidablePred S] (hS : ∀ i p, S (sqi L i p) ↔ S p) (i) (d : Site L) : wS S (sqi L i d) = wS S d := by
  unfold wS; congr 1
  have : ∀ p, chi p (sqi L i d) = chi (sqi L (ivI i) p) d := fun p => by rw [chi_om, chi_om, sqi_dt]
  simp only [this]
  rw [← Equiv.sum_comp (sqe L (ivI i)) fun p => if S p then conj (chi p d) else 0]
  refine Finset.sum_congr rfl fun p _ => ?_
  show _ = if S (sqi L (ivI i) p) then conj (chi (sqi L (ivI i) p) d) else 0
  simp only [hS]
lemma wS_im (S : Site L → Prop) [DecidablePred S] (hS : ∀ i p, S (sqi L i p) ↔ S p) (d : Site L) : (wS S d).im = 0 := by
  have h1 := wS_sq S hS (true, true, false) d
  have e : sqi L (true, true, false) d = -d := by simp [sqi, HI.sq]; rfl
  rw [e] at h1
  have h2 : wS S (-d) = conj (wS S d) := by
    unfold wS; rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]; congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [← chi_conj]
    · simp
  rw [h2] at h1; exact Complex.conj_eq_iff_im.mp h1
lemma wS_zero (S : Site L → Prop) [DecidablePred S] : 0 ≤ (wS S 0).re ∧ (wS S 0).re ≤ 1 := by
  have : wS S 0 = (((Nn L)⁻¹ * (Finset.univ.filter S).card : ℝ) : ℂ) := by
    unfold wS; simp only [chi_zero, map_one]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; push_cast; rfl
  rw [this, Complex.ofReal_re]
  have hN := Nn_pos (L := L)
  refine ⟨by positivity, ?_⟩
  rw [inv_mul_le_iff₀ hN, mul_one]
  have h1 : ((Finset.univ.filter S).card : ℝ) ≤ Fintype.card (Site L) := by exact_mod_cast Finset.card_le_univ _
  have h2 : (Fintype.card (Site L) : ℝ) = Nn L := by have := card_site (L := L); exact_mod_cast this
  linarith
lemma massD_c {ρ : SOp L} {c : Site L → ℂ} (h : ∀ x y, T2 ρ x y = c (y - x)) (S : Site L → Prop) [DecidablePred S] : massD (bS L) ρ S = (∑ d, wS S d * c d).re := by
  have key : ∀ p, ex ρ ((bp (bS L) p)ᴴ * bp (bS L) p) = (Nn L : ℂ)⁻¹ * ∑ d, conj (chi p d) * c d := by
    intro p
    rw [bpbp, ex_sum']
    have : ∀ x : Site L, ex ρ (∑ y, (star (((Nn L)⁻¹ : ℂ) * conj (chi p x)) * (((Nn L)⁻¹ : ℂ) * conj (chi p y))) • ((bS L x)ᴴ * bS L y)) =
        (Nn L : ℂ)⁻¹ * ((Nn L : ℂ)⁻¹ * ∑ d, conj (chi p d) * c d) := by
      intro x
      rw [ex_sum', ← Equiv.sum_comp (Equiv.addRight x), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      show ex ρ ((star (((Nn L)⁻¹ : ℂ) * conj (chi p x)) * (((Nn L)⁻¹ : ℂ) * conj (chi p (d + x)))) • ((bS L x)ᴴ * bS L (d + x))) = _
      rw [ex_smul']; have h1 := h x (d + x); unfold T2 at h1; rw [h1, add_sub_cancel_right, chi_add, map_mul, StarMul.star_mul, Complex.star_def, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
      have := chi_unit p x
      linear_combination ((Nn L : ℂ)⁻¹ * (Nn L : ℂ)⁻¹ * conj (chi p d) * c d) * this
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site, ← mul_assoc, mul_inv_cancel₀ NnC, one_mul]
  unfold massD; simp only [key]
  have e : ∑ d, wS S d * c d = ∑ p, if S p then (Nn L : ℂ)⁻¹ * ∑ d, conj (chi p d) * c d else 0 := by
    unfold wS; simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · exact Finset.sum_congr rfl fun d _ => by ring
    · simp
  rw [e, Complex.re_sum]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
/-- change of a mass under the symmetric average -/
lemma mass_avg {ρ σ : SOp L} {c : Site L → ℂ} (h : ∀ x y, T2 ρ x y = c (y - x))
    (h' : ∀ x y, T2 σ x y = if y - x = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i (y - x))).re : ℝ) : ℂ))
    (S : Site L → Prop) [DecidablePred S] (hS : ∀ i p, S (sqi L i p) ↔ S p) : |massD (bS L) σ S - massD (bS L) ρ S| ≤ |1/2 - (c 0).re| := by
  rw [massD_c (c := fun d => if d = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i d)).re : ℝ) : ℂ)) h' S, massD_c h S]
  let f : Site L → ℝ := fun d => if d = 0 then 0 else (wS S d).re * (c d).re
  have f1 : (∑ d, wS S d * c d).re = (wS S 0).re * (c 0).re + ∑ d, f d := by
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Site L)), ← Finset.add_sum_erase _ f (Finset.mem_univ (0 : Site L))]
    simp only [f, if_true, zero_add]; rw [Complex.mul_re, wS_im S hS, zero_mul, sub_zero]; congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [if_neg (Finset.ne_of_mem_erase hd), Complex.mul_re, wS_im S hS, zero_mul, sub_zero]
  have f2 : (∑ d, wS S d * (if d = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i d)).re : ℝ) : ℂ))).re = (wS S 0).re * (1/2) + ∑ d, (1/8) * ∑ i, f (sqi L i d) := by
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Site L)), ← Finset.add_sum_erase _ (fun d => (1/8) * ∑ i, f (sqi L i d)) (Finset.mem_univ (0 : Site L))]
    simp only [f, if_true, sqi_zero, Finset.sum_const_zero, mul_zero, zero_add]; congr 1
    · rw [Complex.mul_re, wS_im S hS, zero_mul, sub_zero]; norm_num
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd := Finset.ne_of_mem_erase hd
    rw [if_neg hd, Complex.re_mul_ofReal]
    simp only [if_neg (sqi_ne _ hd), wS_sq S hS]; rw [← Finset.mul_sum]; ring
  have f3 : ∑ d, (1/8) * ∑ i, f (sqi L i d) = ∑ d, f d := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ i, ∑ d, f (sqi L i d) = ∑ d, f d := fun i => Equiv.sum_comp (sqe L i) f
    simp only [this]; rw [Finset.sum_const]; simp [Fintype.card_prod]
  rw [f1, f2, f3]
  have := wS_zero S
  rw [show (wS S 0).re * (1/2) + ∑ d, f d - ((wS S 0).re * (c 0).re + ∑ d, f d) = (wS S 0).re * (1/2 - (c 0).re) by ring, abs_mul, abs_of_nonneg this.1]
  exact mul_le_of_le_one_left (abs_nonneg _) this.2
/-- energy from the correlation function -/
lemma en_c {ρ : SOp L} {c : Site L → ℂ} (h : ∀ x y, T2 ρ x y = c (y - x)) :
    (ex ρ (HX L)).re = -(1/2) * (Nn L * ∑ j, ((c (e1 L j)).re + (c (-e1 L j)).re)) := by
  unfold HX Exch; rw [← neg_smul, ex_smul', ex_sum', show (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]; congr 1
  rw [Fintype.sum_prod_type]
  have : ∀ x : Site L, ∑ j, ex ρ ((bS L (Link.fst (x, j)))ᴴ * bS L (Link.snd (x, j)) + (bS L (Link.snd (x, j)))ᴴ * bS L (Link.fst (x, j))) = ∑ j, (c (e1 L j) + c (-e1 L j)) := by
    intro x; refine Finset.sum_congr rfl fun j _ => ?_
    rw [ex_add']; have a := h x (x + e1 L j); have b := h (x + e1 L j) x
    rw [add_sub_cancel_left] at a; rw [sub_add_cancel_left] at b
    exact congrArg₂ (· + ·) a b
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site, Complex.re_ofReal_mul, Complex.re_sum]; simp only [Complex.add_re]
lemma e1_ne (hL : 2 ≤ L) (j : Bool) : e1 L j ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h; cases j
  · exact one_ne_zero (congrArg Prod.fst h)
  · exact one_ne_zero (congrArg Prod.snd h)
lemma en_avg (hL : 2 ≤ L) {ρ σ : SOp L} {c : Site L → ℂ} (h : ∀ x y, T2 ρ x y = c (y - x))
    (h' : ∀ x y, T2 σ x y = if y - x = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i (y - x))).re : ℝ) : ℂ)) : (ex σ (HX L)).re = (ex ρ (HX L)).re := by
  rw [en_c (c := fun d => if d = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i d)).re : ℝ) : ℂ)) h', en_c h]; congr 2
  have : ∀ i, ∑ j, ((c (sqi L i (e1 L j))).re + (c (sqi L i (-e1 L j))).re) = ∑ j, ((c (e1 L j)).re + (c (-e1 L j)).re) := by
    intro i; simp only [sqi_neg]; unfold sqi; simp only [sq_e1]
    obtain ⟨a, b, k⟩ := i; rw [Fintype.sum_bool, Fintype.sum_bool]
    cases a <;> cases b <;> cases k <;> simp <;> ring
  have e2 : ∀ j, (if e1 L j = 0 then (1/2:ℂ) else (((1/8) * ∑ i, (c (sqi L i (e1 L j))).re : ℝ) : ℂ)).re + (if -e1 L j = 0 then (1/2:ℂ) else (((1/8) * ∑ i, (c (sqi L i (-e1 L j))).re : ℝ) : ℂ)).re
      = (1/8) * ∑ i, ((c (sqi L i (e1 L j))).re + (c (sqi L i (-e1 L j))).re) := by
    intro j; rw [if_neg (e1_ne hL j), if_neg (neg_ne_zero.mpr (e1_ne hL j)), Complex.ofReal_re, Complex.ofReal_re, Finset.sum_add_distrib]; ring
  simp only [e2]; rw [← Finset.mul_sum, Finset.sum_comm]; simp only [this]; rw [Finset.sum_const]; simp [Fintype.card_prod]; ring

/-! ## the average -/
def gE (k : Site L × (Bool × Bool × Bool)) : Site L ≃ Site L := (sqe L k.2).trans (Equiv.addRight k.1)
def r0 (ρ : SOp L) : SOp L := blk occ ρ
def r1 (ρ : SOp L) : SOp L := ((Fintype.card (Site L × (Bool × Bool × Bool)) : ℝ) : ℂ)⁻¹ • ∑ k, permS (gE k) (r0 ρ)
def r2 (ρ : SOp L) : SOp L := (1/2:ℂ) • (r1 ρ + cjm (r1 ρ))
def r3 (ρ : SOp L) : SOp L := (1/2:ℂ) • (r2 ρ + flp (r2 ρ))
lemma avgS_eq (ρ : SOp L) : avgS ρ = r3 ρ := by
  have h1 : (((Nn L * 8 : ℝ) : ℂ)⁻¹ • ∑ a : Site L, ∑ i : Bool × Bool × Bool, permS (fun x => HI.sq L i.1 i.2.1 i.2.2 x + a) (r0 ρ)) = r1 ρ := by
    unfold r1; rw [Fintype.sum_prod_type (f := fun k => permS (gE k) (r0 ρ))]; refine congrArg₂ (· • ·) ?_ rfl; congr 2
    rw [Fintype.card_prod]; push_cast; rw [show ((Fintype.card (Site L) : ℕ) : ℝ) = Nn L by have := card_site (L := L); exact_mod_cast this]; simp [Fintype.card_prod]
  have h2 : (fun s s' => (r1 ρ s s' + conj (r1 ρ s s')) / 2 : SOp L) = r2 ρ := by
    ext s s'; unfold r2; rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; show _ = _ * (r1 ρ s s' + conj (r1 ρ s s')); ring
  have h3 : (fun s s' => (r2 ρ s s' + r2 ρ (flipS s) (flipS s')) / 2 : SOp L) = r3 ρ := by
    ext s s'; unfold r3; rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; show _ = _ * (r2 ρ s s' + r2 ρ (flipS s) (flipS s')); ring
  rw [← h3, ← h2, ← h1]; rfl
lemma r1_app (ρ : SOp L) (s s' : Spin L) : r1 ρ s s' = ((Fintype.card (Site L × (Bool × Bool × Bool)) : ℝ) : ℂ)⁻¹ * ∑ k, r0 ρ (pE (gE k) s) (pE (gE k) s') := by
  unfold r1; rw [Matrix.smul_apply, Matrix.sum_apply]; rfl
lemma r1_perm (ρ : SOp L) (g : Site L ≃ Site L) (e : Site L × (Bool × Bool × Bool) ≃ Site L × (Bool × Bool × Bool)) (h : ∀ k x, g (gE k x) = gE (e k) x) : permS g (r1 ρ) = r1 ρ := by
  ext s s'; show r1 ρ (pE g s) (pE g s') = _
  rw [r1_app, r1_app]; congr 1
  rw [← Equiv.sum_comp e fun k => r0 ρ (pE (gE k) s) (pE (gE k) s')]; refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ s : Spin L, pE (gE k) (pE g s) = pE (gE (e k)) s := fun s => by funext x; show s (g (gE k x)) = s (gE (e k) x); rw [h]
  rw [this, this]
lemma r3_perm (ρ : SOp L) (g : Site L ≃ Site L) (h : permS g (r1 ρ) = r1 ρ) : permS g (r3 ρ) = r3 ρ := by
  have h' : ∀ s s', r1 ρ (pE g s) (pE g s') = r1 ρ s s' := fun s s' => congrFun (congrFun h s) s'
  have h2 : ∀ s s', r2 ρ (pE g s) (pE g s') = r2 ρ s s' := fun s s' => by
    unfold r2; rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply]; unfold cjm; rw [h']
  ext s s'; show r3 ρ (pE g s) (pE g s') = _
  unfold r3; rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, h2]; congr 2
  exact h2 (flipS s) (flipS s')
lemma r3_symm {ρ : SOp L} (h : IsState ρ) : Symm (r3 ρ) := by
  have s0 : IsState (r0 ρ) := st_blk occ h
  have s1 : IsState (r1 ρ) := st_mix _ fun k => st_sub (pE (gE k)) s0
  have s2 : IsState (r2 ρ) := st_half s1 (st_cj s1)
  have s3 : IsState (r3 ρ) := st_half s2 (st_sub fE s2)
  have ax1 : ∀ s s', occ s ≠ occ s' → r1 ρ s s' = 0 := fun s s' hs => by
    rw [r1_app, Finset.sum_eq_zero, mul_zero]; intro k _; unfold r0 blk; rw [occ_perm, occ_perm, if_neg hs]
  have ax2 : ∀ s s', occ s ≠ occ s' → r2 ρ s s' = 0 := fun s s' hs => by
    unfold r2; rw [Matrix.smul_apply, Matrix.add_apply]; unfold cjm; rw [ax1 s s' hs]; simp
  refine ⟨s3, fun a => ?_, fun a b c => ?_, fun s s' hs => ?_, fun s s' => ?_, fun s s' => ?_⟩
  · exact r3_perm ρ (Equiv.addRight a) (r1_perm ρ _ (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl _)) fun k x => by
      show sqi L k.2 x + k.1 + a = sqi L k.2 x + (k.1 + a); rw [add_assoc])
  · exact r3_perm ρ (sqE L a b c) (r1_perm ρ _ (Equiv.prodCongr (sqE L a b c) (Equiv.ofBijective _ (mlI_bij (a, b, c)))) fun k x => by
      show sqi L (a, b, c) (sqi L k.2 x + k.1) = sqi L (mlI (a, b, c) k.2) x + sqi L (a, b, c) k.1; rw [sqi_add, sqi_ml])
  · by_contra hc; apply hs; unfold r3; rw [Matrix.smul_apply, Matrix.add_apply, ax2 s s' hc]
    have : flp (r2 ρ) s s' = 0 := ax2 (flipS s) (flipS s') fun e => hc (by have a := occ_flip s; have b := occ_flip s'; omega)
    rw [this]; simp
  · have r : ∀ s s', conj (r2 ρ s s') = r2 ρ s s' := fun s s' => by
      unfold r2; rw [Matrix.smul_apply, Matrix.add_apply]; unfold cjm; rw [smul_eq_mul, map_mul, map_add, Complex.conj_conj, add_comm]; congr 1; norm_num [Complex.conj_ofNat]
    unfold r3; rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add, r]
    have : conj (flp (r2 ρ) s s') = flp (r2 ρ) s s' := r _ _
    rw [this]; congr 1; norm_num [Complex.conj_ofNat]
  · unfold r3; rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, add_comm]; congr 2
    show r2 ρ (flipS (flipS s)) (flipS (flipS s')) = _
    have : ∀ s : Spin L, flipS (flipS s) = s := fun s => by funext x; simp [flipS]
    rw [this, this]
lemma T2_add (ρ ρ' : SOp L) (x y) : T2 (ρ + ρ') x y = T2 ρ x y + T2 ρ' x y := ex_addl _ _ _
lemma T2_smul (c : ℂ) (ρ : SOp L) (x y) : T2 (c • ρ) x y = c * T2 ρ x y := ex_smull _ _ _
lemma r3_T {ρ : SOp L} (h : IsState ρ) (ht : TransInv ρ) (x y : Site L) :
    T2 (r3 ρ) x y = if y - x = 0 then 1/2 else (((1/8) * ∑ i, (T2 ρ 0 (sqi L i (y - x))).re : ℝ) : ℂ) := by
  have tr : ∀ x y, T2 ρ x y = T2 ρ 0 (y - x) := fun x y => by
    have := T2_perm (Equiv.addRight x) ρ x y; rw [show permS (Equiv.addRight x) ρ = ρ from ht x] at this
    rw [this]; congr 1 <;> simp [sub_eq_add_neg]
  have t1 : ∀ x y, T2 (r1 ρ) x y = (1/8:ℂ) * ∑ i, T2 ρ 0 (sqi L i (y - x)) := fun x y => by
    unfold r1; rw [T2_smul]; unfold T2; rw [ex_suml]
    have : ∀ k : Site L × (Bool × Bool × Bool), ex (permS (gE k) (r0 ρ)) ((bS L x)ᴴ * bS L y) = T2 ρ 0 (sqi L (ivI k.2) (y - x)) := fun k => by
      have h := T2_perm (gE k) (r0 ρ) x y; unfold r0 at h; rw [T2_blk, tr] at h
      have e : ∀ x, (gE k).symm x = sqi L (ivI k.2) (x - k.1) := fun x => by
        show (sqe L k.2).symm ((Equiv.addRight k.1).symm x) = _; rw [sqe_symm]; simp [sub_eq_add_neg]
      rw [e, e, ← sqi_sub, sub_sub_sub_cancel_right] at h; exact h
    simp only [this]; rw [Fintype.sum_prod_type]; dsimp only; rw [Finset.sum_const, sum_iv fun i => T2 ρ 0 (sqi L i (y - x)), Fintype.card_prod, Finset.card_univ, nsmul_eq_mul]
    have c0 : (Fintype.card (Site L) : ℂ) ≠ 0 := by rw [card_site]; exact NnC
    push_cast; rw [show (Fintype.card (Bool × Bool × Bool) : ℂ) = 8 by simp [Fintype.card_prod]]; unfold T2; field_simp
  have s1 : IsState (r1 ρ) := st_mix _ fun k => st_sub (pE (gE k)) (st_blk occ h)
  have s2 : IsState (r2 ρ) := st_half s1 (st_cj s1)
  have t2 : ∀ x y, T2 (r2 ρ) x y = (((1/8) * ∑ i, (T2 ρ 0 (sqi L i (y - x))).re : ℝ) : ℂ) := fun x y => by
    unfold r2; rw [T2_smul, T2_add, T2_cj, Complex.add_conj, t1, show (1/8:ℂ) = ((1/8:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]; push_cast; ring
  unfold r3; rw [T2_smul, T2_add, T2_flp s2]
  by_cases e : x = y
  · subst e; rw [if_pos rfl, if_pos (sub_self _)]; ring
  · rw [if_neg e, if_neg (fun h => e (sub_eq_zero.mp h).symm), T2_herm s2.herm x y, t2, Complex.conj_ofReal]; ring
end Sp

theorem I_13_proof {D : Local} (hD : D.Good) {Ctr C3 ε3 : ℝ} (hC : 0 ≤ C3) (h3 : I_3 D Ctr C3 ε3) : I_13 D Ctr (3 * C3) ε3 := by
  intro ε h0 hl
  obtain ⟨Λ, h⟩ := h3 ε h0 hl
  refine ⟨max Λ 4, fun L nz hE hL μ hμ ht ρ hρ => ?_⟩
  have h4 : 4 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hq, hx⟩ := h L nz hE ((le_max_left _ _).trans hL) μ hμ ht ρ (Or.inr hρ)
  have st := canon_state hD (Or.inr hρ : Canon D L ε μ ρ)
  obtain ⟨f1, f2, f3, -, f5, f6⟩ := I_2_proof hD L nz hE ρ st
  have tr := f2 (hcov_proof hD L nz ε μ ρ hE h4 hρ)
  set σ0 := fill D ρ with hσ0
  have hN := Nn_pos (L := L)
  have hT := r3_T f1 tr
  have tr' : ∀ x y, T2 σ0 x y = T2 σ0 0 (y - x) := fun x y => by
    have := T2_perm (Equiv.addRight x) σ0 x y; rw [show permS (Equiv.addRight x) σ0 = σ0 from tr x] at this
    rw [this]; congr 1 <;> simp [sub_eq_add_neg]
  have hcard : ((Fintype.card (Site L) : ℕ) : ℝ) = Nn L := by have := card_site (L := L); exact_mod_cast this
  have nu : |1/2 - (T2 σ0 0 0).re| ≤ 3 * C3 * ε^2 * ε := by
    have EQ : ex ρ (Qop L) = ((Nn L / 2 : ℝ) : ℂ) := canon_eig hD (Or.inr hρ : Canon D L ε μ ρ) fun χ hχ => Q_sec hχ.1
    have e1 : ex σ0 (nS L) = Nn L * T2 σ0 0 0 := by
      unfold nS; rw [ex_sum', Finset.sum_congr rfl fun x _ => (show ex σ0 ((bS L x)ᴴ * bS L x) = T2 σ0 0 0 from (tr' x x).trans (by rw [sub_self])), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site]
    rw [EQ, e1] at f6
    have a := (Complex.abs_re_le_norm _).trans f6
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at a
    have b : 3 * ∑ x, (ex ρ (D.qF x)).re ≤ Nn L * (3 * C3 * ε^2 * ε) := by
      have := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Site L))) => hq x
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at this; linarith
    have c : Nn L * |1/2 - (T2 σ0 0 0).re| ≤ Nn L * (3 * C3 * ε^2 * ε) := by
      calc _ = |Nn L * (T2 σ0 0 0).re - Nn L / 2| := by rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN, ← abs_neg]; congr 1; ring
        _ ≤ _ := a.trans b
    exact le_of_mul_le_mul_left c hN
  have mm : ∀ (S : Site L → Prop) [DecidablePred S], massD (bS L) σ0 S = massD D.bF ρ S := fun S _ => by unfold massD; simp only [f5]
  have key : ∀ (S : Site L → Prop) [DecidablePred S], (∀ i p, S (sqi L i p) ↔ S p) → |massD (bS L) (avgS σ0) S - massD D.bF ρ S| ≤ 3 * C3 * ε^2 * ε := fun S _ hS => by
    rw [← mm S, avgS_eq]; exact (mass_avg tr' hT S hS).trans nu
  have mz : ∀ {C : Type} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (ω : Matrix C C ℂ), mZero b ω = massD b ω fun p => p = 0 := fun b ω => by
    unfold mZero massD; rw [Finset.sum_ite_eq' Finset.univ (0 : Site L)]; simp
  refine ⟨?_, ?_, fun u hu => ⟨key _ fun i p => ?_, key _ fun i p => ?_, ?_⟩, fun y hy => ?_⟩
  · rw [avgS_eq]; exact r3_symm f1
  · unfold exc; rw [avgS_eq, en_avg (by omega) tr' hT, div_le_iff₀ hN]
    have := mul_nonneg (mul_nonneg hC h0.le) hN.le; linarith
  · rw [pinf_sqi]
  · rw [pinf_sqi]
  · rw [mz, mz]; exact key _ fun i p => ⟨fun h => by by_contra hp; exact sqi_ne i hp h, fun h => by rw [h, sqi_zero]⟩
  · rw [avgS_eq]; have := hT 0 y; rw [sub_zero, if_neg hy] at this
    show (T2 _ 0 y).re = _
    rw [this, Complex.ofReal_re]; congr 1; exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (f3 _ _)
#print axioms I_13_proof
end FH.HX13
