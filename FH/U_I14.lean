/- FH.U_I14: copy of FH.HX_I14 (proof of Lemma I.14) on top of FH.U_I13 (name clash `FH.HX.r2`). -/
/-
FH.HX_I14: Lemma I.14 (readout) proved from Lemma I.3: `I_14_proof`.
Deviation: every bound uses `2|ρ(Mq)| ≤ ε‖M‖² + ρ(q)/ε` in place of the square root; the sum in (I29) is done over all pairs `x ≠ y`,
so translation invariance of `ρ_L` is not needed there.
-/
import FH.HX_SW
import FH.U_I13

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX13
open FH.HI FH.HR FH.HX

section Gen
variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
lemma ex_star' (h : Herm ρ) (A : Matrix n n ℂ) : ex ρ Aᴴ = conj (ex ρ A) := by
  unfold ex; rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, show ρᴴ = ρ from h, trace_mul_comm]
lemma ex_sq_nn (h : IsState ρ) (A : Matrix n n ℂ) : 0 ≤ (ex ρ (Aᴴ * A)).re := ex_nonneg h fun v => by rw [ev_self]; positivity
lemma ex_le (h : IsState ρ) (A : Matrix n n ℂ) : (ex ρ (Aᴴ * A)).re ≤ opN A ^ 2 := by
  have := ex_nonneg h (A := ((opN A ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A) fun v => by
    have e : ev v (((opN A ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A) = ((opN A ^ 2 : ℝ) : ℂ) * ev v 1 - ev v (Aᴴ * A) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
    have o : (ev v (1 : Matrix n n ℂ)).re = ‖v‖^2 := by have := ev_self v (1 : Matrix n n ℂ); rwa [conjTranspose_one, one_mul, act_one] at this
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, ev_self, o, ← mul_pow]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_act_le A v) 2)
  rw [ex_sub', ex_smul', ex_one h, mul_one, Complex.sub_re, Complex.ofReal_re] at this; linarith
/-- Cauchy–Schwarz with a weight -/
lemma cs2 (h : IsState ρ) (A B : Matrix n n ℂ) {s : ℝ} (hs : 0 < s) : 2 * ‖ex ρ (Aᴴ * B)‖ ≤ s * (ex ρ (Aᴴ * A)).re + (ex ρ (Bᴴ * B)).re / s := by
  obtain ⟨w, w1, w2⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w * ex ρ (Aᴴ * B) = ‖ex ρ (Aᴴ * B)‖ := by
    by_cases z : ex ρ (Aᴴ * B) = 0
    · exact ⟨1, by simp, by rw [z]; simp⟩
    · have nz : (‖ex ρ (Aᴴ * B)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z
      refine ⟨conj (ex ρ (Aᴴ * B)) / ‖ex ρ (Aᴴ * B)‖, by rw [norm_div, RCLike.norm_conj]; simp [z], ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff nz, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have p := ex_sq_nn h (((s:ℂ) * conj w) • A - B)
  have hw : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w1]; simp
  have e : (((s:ℂ) * conj w) • A - B)ᴴ * (((s:ℂ) * conj w) • A - B) = ((s^2 : ℝ):ℂ) • (Aᴴ * A) - (s:ℂ) • (w • (Aᴴ * B)) - (s:ℂ) • (w • (Aᴴ * B))ᴴ + Bᴴ * B := by
    have c1 : star ((s:ℂ) * conj w) = s * w := by simp
    rw [conjTranspose_sub, conjTranspose_smul, c1, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show (s:ℂ) * w * (s * conj w) = ((s^2:ℝ):ℂ) by rw [show (s:ℂ) * w * (s * conj w) = s^2 * (w * conj w) by ring, hw]; push_cast; ring]
    rw [smul_smul, smul_smul, Complex.star_def]; abel
  rw [e, ex_add', ex_sub', ex_sub', ex_smul', ex_smul', ex_smul', ex_smul', ex_star' h.herm, ex_smul', w2] at p
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.conj_ofReal, Complex.ofReal_re] at p
  have : 2 * ‖ex ρ (Aᴴ * B)‖ * s ≤ (s * (ex ρ (Aᴴ * A)).re + (ex ρ (Bᴴ * B)).re / s) * s := by
    rw [add_mul, div_mul_cancel₀ _ hs.ne']; nlinarith
  exact le_of_mul_le_mul_right this hs
lemma ex_Mq (h : IsState ρ) {M q : Matrix n n ℂ} (hq : qᴴ = q) (hqq : q * q = q) {s a c : ℝ} (hs : 0 < s) (ha : opN M ≤ a) (hc : (ex ρ q).re ≤ c * s^2) :
    ‖ex ρ (M * q)‖ ≤ (a^2 + c) * s ∧ ‖ex ρ (q * M)‖ ≤ (a^2 + c) * s := by
  have key : ∀ M : Matrix n n ℂ, opN M ≤ a → ‖ex ρ (M * q)‖ ≤ (a^2 + c) * s := fun M ha => by
    have k := cs2 h Mᴴ q hs
    rw [conjTranspose_conjTranspose, hq, hqq] at k
    have b := ex_le h Mᴴ; rw [conjTranspose_conjTranspose] at b
    have b2 : opN Mᴴ ^ 2 ≤ a^2 := pow_le_pow_left₀ (opN_nonneg _) ((opN_star_le M).trans ha) 2
    have d : (ex ρ q).re / s ≤ c * s := by rw [div_le_iff₀ hs]; nlinarith
    have q0 : 0 ≤ (ex ρ q).re := by have := ex_sq_nn h q; rwa [hq, hqq] at this
    have : 0 ≤ c * s := le_trans (div_nonneg q0 hs.le) d
    nlinarith [mul_le_mul_of_nonneg_left (b.trans b2) hs.le, mul_nonneg hs.le (sq_nonneg a)]
  refine ⟨key M ha, ?_⟩
  have := key Mᴴ ((opN_star_le M).trans ha)
  rwa [show Mᴴ * q = (q * M)ᴴ by rw [conjTranspose_mul, hq], ex_star' h.herm, RCLike.norm_conj] at this
omit [Fintype n] in
lemma cT_sub1 {P : Matrix n n ℂ} (h : Pᴴ = P) : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, h]
lemma split4 {P A : Matrix n n ℂ} (h : Pᴴ = P) (hh : P * P = P) :
    Aᴴ * A = (P * A * P)ᴴ * (P * A * P) + ((1 - P) * A * P)ᴴ * ((1 - P) * A * P) + (1 - P) * (Aᴴ * A) + P * (Aᴴ * A) * (1 - P) := by
  have q2 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, mul_sub, mul_sub, hh]; simp
  have a : (P * A * P)ᴴ * (P * A * P) = P * Aᴴ * P * A * P := by
    rw [conjTranspose_mul, conjTranspose_mul, h]
    calc _ = P * Aᴴ * (P * P) * A * P := by simp only [mul_assoc]
      _ = _ := by rw [hh]
  have b : ((1 - P) * A * P)ᴴ * ((1 - P) * A * P) = P * Aᴴ * (1 - P) * A * P := by
    rw [conjTranspose_mul, conjTranspose_mul, h, cT_sub1 h]
    calc _ = P * Aᴴ * ((1 - P) * (1 - P)) * A * P := by simp only [mul_assoc]
      _ = _ := by rw [q2]
  rw [a, b]; noncomm_ring
lemma split2 {P P' A B G : Matrix n n ℂ} (h : Pᴴ = P) (hG : G = P' * B * P') (c1 : Aᴴ * (1 - P') = (1 - P') * Aᴴ) (c2 : (1 - P) * G = G * (1 - P)) :
    Aᴴ * B - (P * A * P)ᴴ * G = ((1 - P') * (Aᴴ * B * P') + Aᴴ * B * (1 - P')) + ((P * Aᴴ * G) * (1 - P) + (1 - P) * (Aᴴ * G)) := by
  have a : (1 - P') * (Aᴴ * B * P') = Aᴴ * B * P' - Aᴴ * G := by
    rw [hG]; calc _ = ((1 - P') * Aᴴ) * (B * P') := by simp only [mul_assoc]
      _ = _ := by rw [← c1]; noncomm_ring
  have b : (P * Aᴴ * G) * (1 - P) = P * Aᴴ * G - P * Aᴴ * P * G := by
    rw [mul_assoc, ← c2]; noncomm_ring
  rw [a, b, conjTranspose_mul, conjTranspose_mul, h]; noncomm_ring
lemma ex_norm_le (h : IsState ρ) (A : Matrix n n ℂ) : ‖ex ρ A‖ ≤ opN A := by
  have := (ex_Mq h (q := 1) (M := A) (s := 1) (a := opN A) (c := 1) (by simp) (by simp) one_pos le_rfl (by rw [ex_one h]; simp)).1
  by_cases h0 : opN A = 0
  · have k := cs2 h Aᴴ 1 one_pos
    rw [conjTranspose_conjTranspose, mul_one, one_mul] at k
    have hz : A = 0 := mat_ext fun v => by
      have := norm_act_le A v; rw [h0, zero_mul] at this
      have z := act_smul (0:ℂ) (0 : Matrix n n ℂ) v; simp at z; rw [z]; exact norm_le_zero_iff.mp this
    rw [hz]; simp [ex, opN_zero']
  · have p : 0 < opN A := lt_of_le_of_ne (opN_nonneg _) (Ne.symm h0)
    have k := cs2 h Aᴴ 1 (inv_pos.mpr p)
    rw [conjTranspose_conjTranspose, mul_one, conjTranspose_one, one_mul, ex_one h] at k
    have b := ex_le h Aᴴ; rw [conjTranspose_conjTranspose] at b
    have b2 : opN Aᴴ ^ 2 ≤ opN A^2 := pow_le_pow_left₀ (opN_nonneg _) (opN_star_le A) 2
    have := mul_le_mul_of_nonneg_left (b.trans b2) (inv_pos.mpr p).le
    rw [show (opN A)⁻¹ * opN A^2 = opN A by field_simp] at this
    rw [Complex.one_re, div_inv_eq_mul, one_mul] at k; linarith
end Gen

section Loc
def dl : Matrix Loc Loc ℂ := ∑ j : ZMod 4, sgn j.val • (cLoc (j,true) * cLoc (j+1,false) - cLoc (j,false) * cLoc (j+1,true))
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} {D : Local}
lemma dl_R : R o false dl (Dop o) := by
  have h := R_sum (o := o) Finset.univ fun j : ZMod 4 => (((R.c (o := o) (j,true)).mul (R.c (j+1,false))).add (((R.c (j,false)).mul (R.c (j+1,true))).smul (-1))).smul (sgn j.val)
  simp only [neg_one_smul, ← sub_eq_add_neg] at h; exact h
lemma Dop_emb (x : S) : Dop o x = emb x dl := by have h := (dl_R (o := o)).val x; simpa only [JP, Bool.false_eq_true, if_false, one_mul] using h
lemma cl_n {m : LMode} {s s' : Loc} (h : cLoc m s s' ≠ 0) : nocc s' = nocc s + 1 := by
  rw [cLoc_entry] at h
  by_cases c : s' m = true ∧ s = Function.update s' m false
  · obtain ⟨h1, h2⟩ := c
    have : (Finset.univ.filter fun k => s' k = true) = insert m (Finset.univ.filter fun k => s k = true) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases e : k = m
      · rw [e]; simp [h1]
      · rw [h2, Function.update_of_ne e]; simp [e]
    unfold nocc; rw [this, Finset.card_insert_of_notMem]; simp [h2]
  · rw [if_neg c] at h; exact absurd rfl h
lemma dl_n {s s' : Loc} (h : dl s s' ≠ 0) : nocc s' = nocc s + 2 := by
  have p : ∀ m k, (cLoc m * cLoc k) s s' ≠ 0 → nocc s' = nocc s + 2 := fun m k h => by
    rw [mul_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := cl_n (left_ne_zero_of_mul ht); have := cl_n (right_ne_zero_of_mul ht); omega
  unfold dl at h; rw [Matrix.sum_apply] at h; obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.sub_apply] at hj
  have := right_ne_zero_of_smul hj
  by_contra hc
  exact this (by rw [not_not.mp fun e => hc (p _ _ e), not_not.mp fun e => hc (p _ _ e), sub_zero])
lemma kMk (a b c d : Loc → ℝ) (M : Matrix Loc Loc ℂ) : kb a b * M * kb c d = (inner ℂ (lv b) (act M (lv c)) : ℂ) • kb a d := by
  ext s t
  rw [Matrix.smul_apply, PiLp.inner_apply, mul_apply, smul_eq_mul, Finset.sum_mul]
  simp only [mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [act_apply, RCLike.inner_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  show (a s * b u : ℂ) * M u w * (c w * d t) = M u w * (c w : ℂ) * conj (b u : ℂ) * (a s * d t); rw [Complex.conj_ofReal]; ring
variable (hD : D.Good)
include hD
lemma dl_v (a b : Bool) : (inner ℂ (lv (vv D a)) (act dl (lv (vv D b))) : ℂ) = if a = false ∧ b = true then (D.dstar : ℂ) else 0 := by
  by_cases h : a = false ∧ b = true
  · rw [if_pos h, h.1, h.2]
    have := hD.dval
    rw [Dop_emb, show act (emb () dl) (lift1 D.v4) = up1 (act dl (lv D.v4)) from act_up1 dl (lv D.v4)] at this
    rw [← this]; exact (inner_up1 (lv D.v2) _).symm
  · rw [if_neg h, PiLp.inner_apply]; refine Finset.sum_eq_zero fun s _ => ?_
    rw [act_apply, RCLike.inner_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun t _ => ?_
    show dl s t * ((vv D b t : ℝ) : ℂ) * conj ((vv D a s : ℝ) : ℂ) = 0
    by_cases h1 : dl s t = 0
    · rw [h1]; ring
    by_cases h2 : vv D b t = 0
    · rw [h2]; simp
    by_cases h3 : vv D a s = 0
    · rw [h3]; simp
    have n := dl_n h1
    cases a <;> cases b
    · have := nocc2 hD h2; have := nocc2 hD h3; omega
    · exact absurd ⟨rfl, rfl⟩ h
    · have := nocc2 hD h2; have := nocc4 hD h3; omega
    · have := nocc4 hD h2; have := nocc4 hD h3; omega
/-- `p D p = d_* b` -/
lemma pDp (x : S) : D.pS x * Dop o x * D.pS x = (D.dstar : ℂ) • D.bF x := by
  have a := dl_v hD false false; have b := dl_v hD false true; have c := dl_v hD true false; have d := dl_v hD true true
  simp [vv] at a b c d
  rw [Dop_emb]; unfold Local.pS Local.bF; rw [emb_mul, emb_mul, ← emb_smul]; congr 1
  rw [add_mul, add_mul, mul_add, mul_add, kMk, kMk, kMk, kMk, a, b, c, d]; simp
end Loc

section Main
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] {ρ : FOp L}
include hD
/-- distinct sites, no rotation -/
lemma two_site (h : IsState ρ) {s c : ℝ} (hs : 0 < s) (hc : ∀ x, (ex ρ (D.qF x)).re ≤ c * s^2) {x y : Site L} (hxy : x ≠ y) :
    ‖ex ρ ((Dt L x)ᴴ * Dt L y) - ((D.dstar^2 : ℝ):ℂ) * ex ρ ((D.bF x)ᴴ * D.bF y)‖ ≤ 4 * (64^2 + c) * s := by
  have n1 := Dop_le (oT_inj L) x; have n2 := Dop_le (oT_inj L) y
  set A := Dop (oT L) x with hA; set B := Dop (oT L) y with hB
  have pl : ∀ z : Site L, opN (D.pS z : FOp L) ≤ 1 := fun z => pr_le (pS_star z) (pS_sq hD z)
  have n1' := (opN_star_le A).trans n1
  have cq : Aᴴ * D.qF y = D.qF y * Aᴴ := by rw [hA, Dop_emb, emb_star, qF_emb hD]; exact emb_comm hxy _ _
  have cb : D.qF x * D.bF y = D.bF y * (D.qF x : FOp L) := by rw [qF_emb hD]; unfold Local.bF; exact emb_comm hxy _ _
  have nG : opN ((D.dstar : ℂ) • D.bF y : FOp L) ≤ 8 := by
    rw [← pDp hD (o := oT L), ← hB]; have := tri_le hD (pl y) n2 (pl y); linarith
  have gG : ((D.dstar^2 : ℝ):ℂ) • ((D.bF x)ᴴ * D.bF y) = (D.pS x * A * D.pS x)ᴴ * ((D.dstar : ℂ) • D.bF y : FOp L) := by
    rw [pDp hD (o := oT L) x, conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal]; congr 1; push_cast; ring
  have cG : D.qF x * ((D.dstar : ℂ) • D.bF y) = ((D.dstar : ℂ) • D.bF y) * (D.qF x : FOp L) := by rw [mul_smul_comm, cb, smul_mul_assoc]
  have eG := pDp hD (o := oT L) y
  rw [← hB] at eG
  have d : (Aᴴ * B) - ((D.dstar^2 : ℝ):ℂ) • ((D.bF x)ᴴ * D.bF y) = (D.qF y * (Aᴴ * B * D.pS y) + Aᴴ * B * D.qF y) + ((D.pS x * Aᴴ * ((D.dstar : ℂ) • D.bF y)) * D.qF x + D.qF x * (Aᴴ * ((D.dstar : ℂ) • D.bF y))) := by
    rw [gG]; exact split2 (pS_star x) eG.symm cq cG
  have e0 : ex ρ ((Dt L x)ᴴ * Dt L y) - ((D.dstar^2 : ℝ):ℂ) * ex ρ ((D.bF x)ᴴ * D.bF y) = ex ρ ((Aᴴ * B) - ((D.dstar^2 : ℝ):ℂ) • ((D.bF x)ᴴ * D.bF y)) := by rw [ex_sub', ex_smul']; rfl
  have two : ∀ {M N : FOp L}, opN M ≤ 8 → opN N ≤ 8 → opN (M * N) ≤ 64 := fun {M N} a b => (opN_mul _ _).trans (by have := opN_nonneg M; have := opN_nonneg N; nlinarith)
  have m1 : opN (Aᴴ * B * D.pS y) ≤ 64 := by have := tri_le hD n1' n2 (pl y); linarith
  have m3 : opN (D.pS x * Aᴴ * ((D.dstar : ℂ) • D.bF y)) ≤ 64 := by have := tri_le hD (pl x) n1' nG; linarith
  have t1 := (ex_Mq h (qF_star y) (qF_sq hD y) hs m1 (hc y)).2
  have t2 := (ex_Mq h (qF_star y) (qF_sq hD y) hs (two n1' n2) (hc y)).1
  have t3 := (ex_Mq h (qF_star x) (qF_sq hD x) hs m3 (hc x)).1
  have t4 := (ex_Mq h (qF_star x) (qF_sq hD x) hs (two n1' nG) (hc x)).2
  rw [e0, d, ex_add', ex_add', ex_add']
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_); linarith
/-- same site, no rotation -/
lemma one_site (h : IsState ρ) {s c : ℝ} (hs : 0 < s) (hc : ∀ x, (ex ρ (D.qF x)).re ≤ c * s^2) (x : Site L) :
    D.dstar^2 * (ex ρ ((D.bF x)ᴴ * D.bF x)).re - 2 * (64^2 + c) * s ≤ (ex ρ ((Dt L x)ᴴ * Dt L x)).re := by
  have n1 := Dop_le (oT_inj L) x
  set A := Dop (oT L) x with hA
  have pl : opN (D.pS x : FOp L) ≤ 1 := pr_le (pS_star x) (pS_sq hD x)
  have n1' := (opN_star_le A).trans n1
  have nn : opN (Aᴴ * A) ≤ 64 := (opN_mul _ _).trans (by have := opN_nonneg A; have := opN_nonneg Aᴴ; nlinarith)
  have n2 : opN (D.pS x * (Aᴴ * A)) ≤ 64 := (opN_mul _ _).trans (by have := opN_nonneg (D.pS x : FOp L); have := opN_nonneg (Aᴴ * A); nlinarith)
  have G : ((D.dstar^2 : ℝ):ℂ) • ((D.bF x)ᴴ * D.bF x) = (D.pS x * A * D.pS x)ᴴ * (D.pS x * A * D.pS x) := by
    rw [pDp hD (o := oT L) x, conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal]; congr 1; push_cast; ring
  have d := split4 (A := A) (pS_star (D := D) x) (pS_sq hD x)
  rw [← G] at d
  have t1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (ex_Mq h (qF_star x) (qF_sq hD x) hs nn (hc x)).2)).1
  have t2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (ex_Mq h (qF_star x) (qF_sq hD x) hs n2 (hc x)).1)).1
  have t3 := ex_sq_nn h (D.qF x * A * D.pS x)
  show _ ≤ (ex ρ (Aᴴ * A)).re
  have hQ : (1 - D.pS x : FOp L) = D.qF x := rfl
  rw [hQ] at d
  rw [d, ex_add', ex_add', ex_add', ex_smul', Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]; linarith
end Main

theorem I_14_proof {D : Local} (hD : D.Good) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ {Ctr C3 ε3 : ℝ}, 0 ≤ C3 → I_3 D Ctr C3 ε3 → I_14 D Ctr (C0 + 200 * C3) (min ε3 1) := by
  obtain ⟨CD, cd0, rD⟩ := rot_D hD
  refine ⟨16 * CD + 5 * 64^2, by positivity, fun {Ctr C3 ε3} hC h3 ε h0 hl => ?_⟩
  obtain ⟨Λ, h⟩ := h3 ε h0 (hl.trans_le (min_le_left _ _))
  have l1 : ε ≤ 1 := (hl.trans_le (min_le_right _ _)).le
  refine ⟨Λ, fun L nz hE hL μ hμ ht ρL hρ => ?_⟩
  obtain ⟨u1, u2⟩ := Urot_unit D L ε
  have rT := rhoT_of_rhoL hD hE h0.ne' μ hρ
  have cn : Canon D L ε μ (Urot D L ε * ρL * (Urot D L ε)ᴴ) := Or.inr rT
  obtain ⟨hq, -⟩ := h L nz hE hL μ hμ ht _ cn
  have st := canon_state hD cn
  have tr2 : ∀ x, ex (Urot D L ε * ρL * (Urot D L ε)ᴴ) (D.qF x) = ex (Urot D L ε * ρL * (Urot D L ε)ᴴ) (D.qF 0) := canon_q hD cn
  have EQ : ex (Urot D L ε * ρL * (Urot D L ε)ᴴ) (Qop L) = ((Nn L / 2 : ℝ) : ℂ) := canon_eig hD cn fun χ hχ => Q_sec hχ.1
  obtain ⟨-, -, f3, -, -, f6⟩ := I_2_proof hD L nz hE _ st
  have dc : cj (Urot D L ε) ρL = Urot D L ε * ρL * (Urot D L ε)ᴴ := rfl
  have tr := canon_trans hD cn
  set ρ := Urot D L ε * ρL * (Urot D L ε)ᴴ with hρd
  have hq' : ∀ x, (ex ρ (D.qF x)).re ≤ C3 * ε^2 := fun x => (hq x).trans (by nlinarith [mul_nonneg hC (sq_nonneg ε)])
  have hN := Nn_pos (L := L)
  -- the rotation
  have rot : ∀ x y, ‖ex ρL ((Dt L x)ᴴ * Dt L y) - ex ρ ((Dt L x)ᴴ * Dt L y)‖ ≤ 16 * CD * ε := fun x y => by
    have a1 := rD ε h0.le l1 L x; have a2 := rD ε h0.le l1 L y
    have b1 : opN (Dt L x) ≤ 8 := Dop_le (oT_inj L) x
    have b2 : opN (Dt L y) ≤ 8 := Dop_le (oT_inj L) y
    have b1' : opN (cj (Urot D L ε) (Dt L x))ᴴ ≤ 8 := (opN_star_le _).trans ((opN_unit u1 u2 _).trans b1)
    rw [← ex_cj u2 ρL, dc, cj_mul u2, cj_star, ← ex_sub']
    refine (ex_norm_le st _).trans ?_
    have e : (cj (Urot D L ε) (Dt L x))ᴴ * cj (Urot D L ε) (Dt L y) - (Dt L x)ᴴ * Dt L y = (cj (Urot D L ε) (Dt L x))ᴴ * (cj (Urot D L ε) (Dt L y) - Dt L y) + (cj (Urot D L ε) (Dt L x) - Dt L x)ᴴ * Dt L y := by
      rw [conjTranspose_sub]; noncomm_ring
    rw [e]; refine (opN_add _ _).trans ?_
    have c1 := mul_le_mul b1' a2 (opN_nonneg _) (by norm_num)
    have c2 := mul_le_mul ((opN_star_le _).trans a1) b2 (opN_nonneg _) (by positivity)
    have := opN_mul (cj (Urot D L ε) (Dt L x))ᴴ (cj (Urot D L ε) (Dt L y) - Dt L y)
    have := opN_mul (cj (Urot D L ε) (Dt L x) - Dt L x)ᴴ (Dt L y); linarith
  have far : ∀ x y, x ≠ y → ‖ex ρL ((Dt L x)ᴴ * Dt L y) - ((D.dstar^2 : ℝ):ℂ) * ex ρ ((D.bF x)ᴴ * D.bF y)‖ ≤ (16 * CD + 4 * (64^2 + C3)) * ε := fun x y hxy => by
    have a := rot x y; have b := two_site hD st h0 hq' hxy
    have := norm_add_le (ex ρL ((Dt L x)ᴴ * Dt L y) - ex ρ ((Dt L x)ᴴ * Dt L y)) (ex ρ ((Dt L x)ᴴ * Dt L y) - ((D.dstar^2 : ℝ):ℂ) * ex ρ ((D.bF x)ᴴ * D.bF y))
    rw [sub_add_sub_cancel] at this; linarith
  have d64 : D.dstar^2 ≤ 64 := by have := hD.dbound; nlinarith
  have cst : (16 * CD + 4 * (64^2 + C3)) * ε ≤ (16 * CD + 5 * 64^2 + 200 * C3) * ε := mul_le_mul_of_nonneg_right (by nlinarith) h0.le
  refine ⟨rT, fun y hy => (far 0 y hy.symm).trans cst, ?_, ?_, fun a b c y => rhoL_square hρ a b c y⟩
  · -- same site
    have hcard : ((Fintype.card (Site L) : ℕ) : ℝ) = Nn L := by have := card_site (L := L); exact_mod_cast this
    have bt : ∀ x, ex ρ ((D.bF x)ᴴ * D.bF x) = ex ρ ((D.bF 0)ᴴ * D.bF 0) := fun x => by
      have h1 := ex_cj (TT_im x).u2 ρ ((D.bF 0)ᴴ * D.bF 0)
      rw [tr, cj_mul (TT_im x).u2, cj_star, cov_b hD (TT_im x)] at h1
      rw [← h1, show shift x 0 = x from zero_add x]
    have e1 : ex (fill D ρ) (nS L) = Nn L * ex ρ ((D.bF 0)ᴴ * D.bF 0) := by
      unfold nS; rw [ex_sum', Finset.sum_congr rfl fun x _ => (show ex (fill D ρ) ((bS L x)ᴴ * bS L x) = _ from (f3 x x).trans (bt x)), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site]
    rw [EQ, e1] at f6
    have a := (Complex.abs_re_le_norm _).trans f6
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at a
    have b : 3 * ∑ x, (ex ρ (D.qF x)).re ≤ Nn L * (3 * C3 * ε^2) := by
      have := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Site L))) => hq' x
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at this; linarith
    have c : 1/2 - 3 * C3 * ε^2 ≤ (ex ρ ((D.bF 0)ᴴ * D.bF 0)).re := by
      have := (abs_le.mp (a.trans b)).1; refine le_of_mul_le_mul_left ?_ hN; linarith
    have r0 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (rot 0 0))).1; rw [Complex.sub_re] at r0
    have o := one_site hD st h0 hq' 0
    have e2 : ε^2 ≤ ε := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left c (sq_nonneg D.dstar)
    have k2 : D.dstar^2 * (3 * C3 * ε^2) ≤ 64 * (3 * C3 * ε) := mul_le_mul d64 (by nlinarith) (by positivity) (by norm_num)
    unfold corr; nlinarith [mul_nonneg hC h0.le, mul_nonneg cd0 h0.le]
  · -- the sum
    have E1 : ex ρL ((∑ x, Dt L x)ᴴ * ∑ x, Dt L x) = ∑ x, ∑ y, ex ρL ((Dt L x)ᴴ * Dt L y) := by
      rw [conjTranspose_sum, Finset.sum_mul_sum, ex_sum']; exact Finset.sum_congr rfl fun x _ => ex_sum' _ _ _
    have E2 : mZero D.bF ρ = ((Nn L)^2)⁻¹ * ∑ x, ∑ y, (ex ρ ((D.bF x)ᴴ * D.bF y)).re := by
      have b0 : bp D.bF (0 : Site L) = ((Nn L)⁻¹ : ℂ) • ∑ x, (D.bF x : FOp L) := by
        unfold bp; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [show chi (0 : Site L) x = 1 by rw [chi_om]; unfold dt; simp [om_zero]]; simp
      unfold mZero; rw [b0, conjTranspose_smul, smul_mul_smul_comm, conjTranspose_sum, Finset.sum_mul_sum, ex_smul', ex_sum']
      have : star ((Nn L : ℂ)⁻¹) * (Nn L : ℂ)⁻¹ = (((Nn L ^2)⁻¹ : ℝ) : ℂ) := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]; push_cast; rw [_root_.sq, mul_inv]
      rw [this, Complex.re_ofReal_mul, Complex.re_sum]; congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [ex_sum', Complex.re_sum]
    set K := (16 * CD + 5 * 64^2 + 200 * C3) * ε with hK
    have K0 : 0 ≤ K := by positivity
    have each : ∀ x y, D.dstar^2 * (ex ρ ((D.bF x)ᴴ * D.bF y)).re - K - (if x = y then 64 else 0) ≤ (ex ρL ((Dt L x)ᴴ * Dt L y)).re := fun x y => by
      by_cases e : x = y
      · subst e; rw [if_pos rfl]
        have p1 := ex_sq_nn (normProj_state hρ) (Dt L x)
        have p2 := (ex_le st (D.bF x)).trans (pow_le_pow_left₀ (opN_nonneg _) (bF_opN hD x) 2)
        have p3 := ex_sq_nn st (D.bF x)
        have : D.dstar^2 * (ex ρ ((D.bF x)ᴴ * D.bF x)).re ≤ 64 * 1^2 := mul_le_mul d64 p2 p3 (by norm_num)
        linarith
      · rw [if_neg e]
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans ((far x y e).trans cst))).1
        rw [Complex.sub_re, Complex.re_ofReal_mul] at this; linarith
    have hcard : ((Fintype.card (Site L) : ℕ) : ℝ) = Nn L := by have := card_site (L := L); exact_mod_cast this
    have S := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Site L))) => Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Site L))) => each x y
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum] at S
    unfold ord1; rw [E1, E2, Complex.re_sum, Finset.sum_congr rfl fun x _ => Complex.re_sum _ _]
    have := mul_le_mul_of_nonneg_left S (show 0 ≤ ((Nn L)^2)⁻¹ by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
#print axioms I_14_proof
end FH.HX13
