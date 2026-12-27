/-
FH.HX_TO: Lemma G.2 for the pure model on complex matrices: `Hz_pure` ((a), (H1)), `chi_pure` ((G4)).
-/
import FH.HX_TN

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section real
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
/-- real entries -/
def Rl (A : Matrix n n ℂ) : Prop := ∀ i j, conj (A i j) = A i j
lemma Rl.mul {A B : Matrix n n ℂ} (h : Rl A) (h' : Rl B) : Rl (A * B) := fun i j => by
  rw [mul_apply, map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_mul, h, h']
lemma Rl.add {A B : Matrix n n ℂ} (h : Rl A) (h' : Rl B) : Rl (A + B) := fun i j => by rw [Matrix.add_apply, map_add, h, h']
lemma Rl.sub {A B : Matrix n n ℂ} (h : Rl A) (h' : Rl B) : Rl (A - B) := fun i j => by rw [Matrix.sub_apply, map_sub, h, h']
lemma Rl.neg {A : Matrix n n ℂ} (h : Rl A) : Rl (-A) := fun i j => by rw [Matrix.neg_apply, map_neg, h]
lemma Rl.star {A : Matrix n n ℂ} (h : Rl A) : Rl Aᴴ := fun i j => by rw [conjTranspose_apply, Complex.star_def, h j i]; exact h j i
lemma Rl.smul {A : Matrix n n ℂ} (h : Rl A) (c : ℝ) : Rl ((c:ℂ) • A) := fun i j => by rw [Matrix.smul_apply, smul_eq_mul, map_mul, h, Complex.conj_ofReal]
lemma Rl.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i, Rl (A i)) : Rl (∑ i ∈ s, A i) := fun i j => by
  rw [Matrix.sum_apply, map_sum]; exact Finset.sum_congr rfl fun k _ => h k i j
lemma Rl.one : Rl (1 : Matrix n n ℂ) := fun i j => by rw [one_apply]; split_ifs <;> simp
lemma Rl.pow {A : Matrix n n ℂ} (h : Rl A) (k : ℕ) : Rl (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Rl.one
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma Rl.gexp {A : Matrix n n ℂ} (h : Rl A) (hA : Herm A) (β : ℝ) : Rl (HI.gexp β A) := fun i j => by
  have a := gsum hA β i j
  have b := (Complex.continuous_conj.tendsto _).comp a
  have b' : HasSum (fun k : ℕ => conj ((((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (A ^ k) i j)) (conj (HI.gexp β A i j)) := a.map (starRingEnd ℂ) Complex.continuous_conj
  have e : (fun k : ℕ => conj ((((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (A ^ k) i j)) = fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (A ^ k) i j := by
    funext k; rw [map_mul, Complex.conj_ofReal, h.pow k]
  rw [e] at b'; exact b'.unique a
lemma gib_im {A F : Matrix n n ℂ} (h : Rl A) (hA : Herm A) (hF : ∀ i j, conj (F i j) = -F i j) (β : ℝ) : (HI.gib β A F).re = 0 := by
  have : conj ((HI.gexp β A * F).trace) = -(HI.gexp β A * F).trace := by
    unfold Matrix.trace; rw [map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_apply, map_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [map_mul, h.gexp hA β, hF]; ring
  have r := congrArg Complex.re this; rw [Complex.conj_re, Complex.neg_re] at r
  unfold HI.gib; rw [Complex.div_ofReal_re, show (HI.gexp β A * F).trace.re = 0 by linarith, zero_div]
lemma opN_l1 (A : Matrix n n ℂ) : opN (l1 A) ≤ opN A := opN_kl A
lemma opN_l2 (A : Matrix n n ℂ) : opN (l2 A) ≤ opN A := opN_kr A
end real

section S
variable {L : ℕ} [NeZero L]
lemma bS_rl (x : HI.Site L) : Rl (bS L x) := fun i j => bS_real x i j
lemma l1_rl {A : SOp L} (h : Rl A) : Rl (l1 A) := fun i j => by unfold l1; rw [kroneckerMap_apply, map_mul, h, Rl.one]
lemma l2_rl {A : SOp L} (h : Rl A) : Rl (l2 A) := fun i j => by unfold l2; rw [kroneckerMap_apply, map_mul, h, Rl.one]
lemma n2_rl (x : HI.Site L) : Rl (n2 x) := (l1_rl ((bS_rl x).star.mul (bS_rl x))).add (l2_rl ((bS_rl x).star.mul (bS_rl x)))
/-- one half of `Ko` -/
def Kh2 (e : Link L) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := (l1 (bS L e.fst))ᴴ * l1 (bS L e.snd) + (l2 (bS L e.fst))ᴴ * l2 (bS L e.snd)
lemma Ko_eq (e : Link L) : Ko e = Kh2 e + (Kh2 e)ᴴ := rfl
lemma Kh2_rl (e : Link L) : Rl (Kh2 e) := ((l1_rl (bS_rl _)).star.mul (l1_rl (bS_rl _))).add ((l2_rl (bS_rl _)).star.mul (l2_rl (bS_rl _)))
lemma Ko_rl (e : Link L) : Rl (Ko e) := (Kh2_rl e).add (Kh2_rl e).star
lemma Y_rl (μ : ℝ) : Rl (two (Hm L μ)) := by
  rw [two_Hm, half_r]; exact (((Rl.sum _ Ko_rl).smul _).neg).sub ((Rl.sum _ n2_rl).smul _)
variable (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
lemma We_rl (e : Link L) : Rl (We f d e) := (Rl.sum _ fun x => (n2_rl x).smul _).sub (Rl.one.smul _)
lemma Je_im (e : Link L) (i j) : conj (Je (bS L) e i j) = -Je (bS L) e i j := by
  have a : Rl ((l1 (bS L e.fst))ᴴ * l2 (bS L e.snd) + (l2 (bS L e.fst))ᴴ * l1 (bS L e.snd)) := ((l1_rl (bS_rl _)).star.mul (l2_rl (bS_rl _))).add ((l2_rl (bS_rl _)).star.mul (l1_rl (bS_rl _)))
  show conj ((Complex.I • (_ - _) : Matrix _ _ ℂ) i j) = -((Complex.I • (_ - _) : Matrix _ _ ℂ) i j)
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, (a.sub a.star) i j]; ring
lemma Fe_im (i j) : conj (Fe f d i j) = -Fe f d i j := by
  unfold Fe; rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sum, half_r, Complex.conj_ofReal, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.add_apply, map_add, mul_apply, mul_apply, map_sum, map_sum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [map_mul, We_rl, Je_im]; ring
  · rw [map_mul, We_rl, Je_im]; ring
lemma l1b (x : HI.Site L) : opN (l1 (bS L x)) ≤ 1 := (opN_l1 _).trans (bS_le x)
lemma l2b (x : HI.Site L) : opN (l2 (bS L x)) ≤ 1 := (opN_l2 _).trans (bS_le x)
lemma Kh2_le (e : Link L) : opN (Kh2 e) ≤ 2 := by
  refine (opN_add _ _).trans ?_
  have a := mul3 ((opN_star_le _).trans (l1b e.fst)) (l1b e.snd); have b := mul3 ((opN_star_le _).trans (l2b e.fst)) (l2b e.snd); linarith
lemma Ko_le (e : Link L) : opN (Ko e) ≤ 4 := by
  rw [Ko_eq]; refine (opN_add _ _).trans ?_; have a := Kh2_le e; have b := (opN_star_le _).trans a; linarith
lemma cardLk : ((Finset.univ : Finset (Link L)).card : ℝ) = 2 * Nn L := by have := cardL (L := L); rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at this

/-- **Lemma G.2(a)**, general `h` -/
theorem Hz_gen {β μ : ℝ} (hβ : 0 < β) (h : ℝ) (j : Bool) : pf β (two (Hm L μ) - (h:ℂ) • Jj (bS L) j) ≤ Real.exp (β * (8 * Nn L * h^2)) * pf β (two (Hm L μ)) := by
  let dd : Link L → ℝ := fun e => if e.2 = j then -1 else 0
  have W : ∀ e, We (fun _ _ => 0) dd e = if e.2 = j then 1 else 0 := fun e => by
    unfold We; simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_sub, dd]; split_ifs <;> simp
  have F : Fe (fun _ _ => 0) dd = Jj (bS L) j := by
    unfold Fe Jj; rw [Fintype.sum_prod_type, Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [W]; rw [Fintype.sum_bool]; cases j <;> simp <;> module
  have O : ∑ e, Oe (fun _ _ => 0) dd e = ∑ e : Link L, if e.2 = j then Ko e else 0 := Finset.sum_congr rfl fun e _ => by
    unfold Oe brk; rw [W]; split_ifs <;> simp
  have dm := fold_dom (fun _ _ => 0) dd (μ := μ) hβ.le h
  rw [F, O] at dm
  set Q := ∑ e : Link L, if e.2 = j then Ko e else 0 with hQ
  have Qh : Herm Q := Herm.sum _ fun e => by split_ifs; exacts [Ko_h e, by unfold Herm; exact conjTranspose_zero]
  have Qn : opN Q ≤ 8 * Nn L := by
    refine (opN_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => (4:ℝ)) fun e _ => ?_).trans ?_)
    · split_ifs; exacts [Ko_le e, by rw [opN_zero']; norm_num]
    · rw [Finset.sum_const, nsmul_eq_mul, cardLk]; linarith
  have hY : Herm (two (Hm L μ)) := two_he (Hm_h μ)
  have hK : Herm (two (Hm L μ) - ((h^2:ℝ):ℂ) • Q) := hY.sub (Qh.rsmul _)
  have g := gvar2 hK (Qh.rsmul (-(h^2))) hβ
  have e : two (Hm L μ) - ((h^2:ℝ):ℂ) • Q - ((-(h^2):ℝ):ℂ) • Q = two (Hm L μ) := by push_cast; module
  rw [e, gib_smul', Complex.re_ofReal_mul, gib_rG] at g
  have q := (Complex.re_le_norm _).trans ((ex_le (rG_state hK β) Q).trans Qn)
  have l : Real.log (pf β (two (Hm L μ) - ((h^2:ℝ):ℂ) • Q)) ≤ β * (8 * Nn L * h^2) + Real.log (pf β (two (Hm L μ))) := by
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ β * h^2 by positivity); linarith
  refine dm.trans ?_
  have p1 := pf_pos hK β; have p2 := pf_pos hY β
  rw [← Real.exp_log p1]; nth_rewrite 1 [← Real.exp_log p2]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr l
/-- (H1) for the pure model -/
theorem Hz_pure {β μ M : ℝ} (hβ : 0 < β) (hM : 0 < M) (hML : M^4 = L) : Hz L β μ M 8 := fun j h hh => by
  refine (Hz_gen hβ h j).trans (le_of_eq ?_); congr 3
  have h2 : h^2 = (M⁻¹)^12 := by rcases hh with e | e <;> rw [e] <;> ring
  rw [h2]; unfold Nn; rw [← hML]; field_simp

/-! ## (b) -/
lemma n2_c1 (x y : HI.Site L) : brk (n2 x) (l1 (bS L y)) = if x = y then -l1 (bS L y) else 0 := by
  have k : brk (nx x) (bS L y) = if x = y then -bS L y else 0 := by
    split_ifs with h
    · subst h; unfold brk nx bS; rw [emb_star, emb_mul, emb_mul, emb_mul, sub_eq_add_neg, ← neg_one_smul ℂ (emb x _), ← emb_smul, ← emb_add, ← neg_one_smul ℂ (emb x _), ← emb_smul]; congr 1
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, mul_apply, Fintype.sum_bool, conjTranspose_apply]; cases a <;> cases b <;> simp
    · unfold brk nx; rw [sub_eq_zero]; unfold bS; rw [emb_star, emb_mul, emb_comm h]
  have c : brk (l2 (nx x)) (l1 (bS L y)) = 0 := by unfold brk l1 l2; rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one, sub_self]
  have a : brk (l1 (nx x)) (l1 (bS L y)) = l1 (brk (nx x) (bS L y)) := by
    unfold brk; rw [← l1_mul, ← l1_mul, sub_eq_add_neg, ← neg_one_smul ℂ, ← l1_smul, ← l1_add]; congr 1; module
  have : brk (n2 x) (l1 (bS L y)) = brk (l1 (nx x)) (l1 (bS L y)) + brk (l2 (nx x)) (l1 (bS L y)) := by unfold n2 brk; rw [add_mul, mul_add]; abel
  rw [this, a, c, k, add_zero]; split_ifs
  · rw [← neg_one_smul ℂ, l1_smul, neg_one_smul]
  · unfold l1; exact zero_kronecker _
lemma n2_c2 (x y : HI.Site L) : brk (n2 x) (l2 (bS L y)) = if x = y then -l2 (bS L y) else 0 := by
  have k : brk (nx x) (bS L y) = if x = y then -bS L y else 0 := by
    split_ifs with h
    · subst h; unfold brk nx bS; rw [emb_star, emb_mul, emb_mul, emb_mul, sub_eq_add_neg, ← neg_one_smul ℂ (emb x _), ← emb_smul, ← emb_add, ← neg_one_smul ℂ (emb x _), ← emb_smul]; congr 1
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, mul_apply, Fintype.sum_bool, conjTranspose_apply]; cases a <;> cases b <;> simp
    · unfold brk nx; rw [sub_eq_zero]; unfold bS; rw [emb_star, emb_mul, emb_comm h]
  have c : brk (l1 (nx x)) (l2 (bS L y)) = 0 := by unfold brk l1 l2; rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one, sub_self]
  have a : brk (l2 (nx x)) (l2 (bS L y)) = l2 (brk (nx x) (bS L y)) := by
    unfold brk; rw [← l2_mul, ← l2_mul, sub_eq_add_neg, ← neg_one_smul ℂ, ← l2_smul, ← l2_add]; congr 1; module
  have : brk (n2 x) (l2 (bS L y)) = brk (l1 (nx x)) (l2 (bS L y)) + brk (l2 (nx x)) (l2 (bS L y)) := by unfold n2 brk; rw [add_mul, mul_add]; abel
  rw [this, a, c, k, zero_add]; split_ifs
  · rw [← neg_one_smul ℂ, l2_smul, neg_one_smul]
  · unfold l2; exact kronecker_zero _
lemma We_c (e : Link L) (A : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) (y : HI.Site L) (h : ∀ x, brk (n2 x) A = if x = y then -A else 0) : brk (We f d e) A = -((f e y : ℂ)) • A := by
  have : brk (We f d e) A = ∑ x, (f e x : ℂ) • brk (n2 x) A := by
    unfold We brk; rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp only [smul_sub, smul_mul_assoc, mul_smul_comm]; rw [Finset.sum_sub_distrib]; abel
  rw [this, Finset.sum_eq_single y]
  · rw [h, if_pos rfl, smul_neg, neg_smul]
  · intro x _ hx; rw [h, if_neg hx, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma brk_st {W A : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ} (hW : Herm W) {c : ℝ} (h : brk W A = (c:ℂ) • A) : brk W Aᴴ = (-(c:ℂ)) • Aᴴ := by
  have := congrArg conjTranspose h; rw [brk_star, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, show Wᴴ = W from hW, brk_swap] at this
  rw [neg_smul, ← this, neg_one_smul, neg_neg]
lemma We_Kh (e : Link L) : brk (We f d e) (Kh2 e) = ((f e e.fst - f e e.snd : ℝ):ℂ) • Kh2 e := by
  have hW := We_h f d e
  have a1 : ∀ y, brk (We f d e) (l1 (bS L y)) = ((-(f e y) : ℝ):ℂ) • l1 (bS L y) := fun y => by rw [We_c f d e _ y fun x => n2_c1 x y]; push_cast; rfl
  have a2 : ∀ y, brk (We f d e) (l2 (bS L y)) = ((-(f e y) : ℝ):ℂ) • l2 (bS L y) := fun y => by rw [We_c f d e _ y fun x => n2_c2 x y]; push_cast; rfl
  unfold Kh2; rw [brk_add', brk_mul', brk_mul', a1, a2, brk_st hW (a1 _), brk_st hW (a2 _)]
  simp only [smul_mul_assoc, mul_smul_comm]; push_cast; module
lemma dbl (e : Link L) : brk (We f d e) (brk (We f d e) (Ko e)) = (((f e e.fst - f e e.snd)^2 : ℝ):ℂ) • Ko e := by
  have h1 := We_Kh f d e; have h2 := brk_st (We_h f d e) h1
  rw [Ko_eq, brk_add', h1, h2, brk_add', brk_smul', brk_smul', h1, h2]; push_cast; module
/-- **Lemma G.2(b)**, (G4) -/
theorem chi_pure {β μ Cf : ℝ} (hβ : 0 < β) (hf : ∀ e x, |f e x| ≤ Cf) :
    chiF β (two (Hm L μ)) (Fe f d) ≤ 32 * Cf^2 * Nn L + 16 * ∑ e, (HI.gib β (two (Hm L μ)) (We f d e * We f d e)).re := by
  have hY : Herm (two (Hm L μ)) := two_he (Hm_h μ)
  have st := rG_state hY β
  have h := chi_dom (O := (1/2:ℂ) • ∑ e, Oe f d e) hY (Fe_h f d) (by rw [half_r]; exact Herm.rsmul (Herm.sum _ fun e => Oe_h f d e) _) hβ (gib_im (Y_rl μ) hY (Fe_im f d) β) (fun h => by
    have := fold_dom f d (μ := μ) hβ.le h
    rwa [show ((2 * h^2 : ℝ):ℂ) • (1/2:ℂ) • ∑ e, Oe f d e = ((h^2:ℝ):ℂ) • ∑ e, Oe f d e by rw [smul_smul]; congr 1; push_cast; ring])
  refine h.trans ?_
  rw [half_r, gib_smul', Complex.re_ofReal_mul, gib_sum, Complex.re_sum]
  have b : ∀ e, (HI.gib β (two (Hm L μ)) (Oe f d e)).re ≤ 4 * (HI.gib β (two (Hm L μ)) (We f d e * We f d e)).re + 4 * Cf^2 := fun e => by
    unfold Oe; rw [gib_add', dbl, gib_smul', gib_smul', Complex.add_re, show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_ofReal_mul, gib_rG, gib_rG, gib_rG]
    have w : (We f d e)ᴴ = We f d e := We_h f d e
    have b1 := (Complex.re_le_norm _).trans ((sn_cs3 st (We f d e) (Ko e) (We f d e)).trans (mul_le_mul_of_nonneg_right (Ko_le e) (mul_nonneg (sn_nn _) (sn_nn _))))
    rw [← pow_two, sn_sq st, w] at b1
    have b2 := (Complex.re_le_norm _).trans ((ex_le st (Ko e)).trans (Ko_le e))
    have b3 : (f e e.fst - f e e.snd)^2 ≤ 4 * Cf^2 := by
      have a1 := hf e e.fst; have a2 := hf e e.snd
      have : |f e e.fst - f e e.snd| ≤ 2 * Cf := (abs_sub _ _).trans (by linarith)
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rw [sq_abs] at this; linarith
    have b4 := mul_le_mul_of_nonneg_left b2 (sq_nonneg (f e e.fst - f e e.snd))
    linarith
  have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => b e
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, cardLk, ← Finset.mul_sum] at this
  linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.Hz_pure
#print axioms FH.HX.Pm.chi_pure
