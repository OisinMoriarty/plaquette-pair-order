/-
FH.HX_A1i: Lemma A.1, items 1 and 2, for the exact ground vectors: `one` gives all one-plaquette fields of `Local.Good`.
-/
import FH.HX_A1h

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev

/-- real matrices -/
def RM {n : Type} (A : Matrix n n ℂ) : Prop := ∀ s s', (starRingEnd ℂ) (A s s') = A s s'
section RM
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
lemma RM.add (a : RM A) (b : RM B) : RM (A + B) := fun s t => by rw [Matrix.add_apply, map_add, a, b]
lemma RM.sub (a : RM A) (b : RM B) : RM (A - B) := fun s t => by rw [Matrix.sub_apply, map_sub, a, b]
lemma RM.mul (a : RM A) (b : RM B) : RM (A * B) := fun s t => by rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, a, b]
lemma RM.smul {c : ℂ} (hc : (starRingEnd ℂ) c = c) (a : RM A) : RM (c • A) := fun s t => by rw [Matrix.smul_apply, smul_eq_mul, map_mul, a, hc]
lemma RM.sum {ι : Type} (S : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i, RM (A i)) : RM (∑ i ∈ S, A i) := fun s t => by
  rw [Matrix.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => h i s t
end RM
lemma cOp_RM {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) (x : S) (m : LMode) : RM (cOp o x m) := fun s s' => by
  rw [cOp_sig]; split_ifs
  · exact sig_conj _ _ _
  · simp
lemma Dop_RM : RM (Dop o1 ()) := RM.sum _ fun j => RM.smul (by unfold sgn; simp) (((cOp_RM _ _ _).mul (cOp_RM _ _ _)).sub ((cOp_RM _ _ _).mul (cOp_RM _ _ _)))
/-- real vectors -/
def RV {n : Type} [Fintype n] (v : Vec n) : Prop := ∀ s, (starRingEnd ℂ) (v s) = v s
lemma RV.im {n : Type} [Fintype n] {v w : Vec n} (a : RV v) (b : RV w) : (inner ℂ v w : ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, PiLp.inner_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [RCLike.inner_apply, map_mul, b s, a s, a s]
lemma RV.act {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {v : Vec n} (a : RM A) (b : RV v) : RV (HI.act A v) := fun s => by
  rw [act_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, a, b]
lemma RV.smul {n : Type} [Fintype n] {v : Vec n} (c : ℝ) (b : RV v) : RV ((c:ℂ) • v) := fun s => by
  rw [PiLp.smul_apply, smul_eq_mul, map_mul, b s, Complex.conj_ofReal]
lemma Dop_8 : opN (Dop o1 ()) ≤ 8 := by
  have c : ∀ m, opN (cOp o1 () m) ≤ 1 := fun m => cOp_le (fun _ _ _ => rfl) () m
  have p : ∀ m k, opN (cOp o1 () m * cOp o1 () k) ≤ 1 := fun m k => (opN_mul _ _).trans (mul_le_one₀ (c m) (opN_nonneg _) (c k))
  unfold Dop
  refine (opN_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun j _ => ?_).trans (by simp; norm_num))
  refine (opN_smul' _ _).trans ?_
  have : ‖sgn j.val‖ = 1 := by unfold sgn; simp
  rw [this, one_mul]
  have := (opN_sub (cOp o1 () (j,true) * cOp o1 () (j+1,false)) (cOp o1 () (j,false) * cOp o1 () (j+1,true)))
  linarith [p (j,true) (j+1,false), p (j,false) (j+1,true)]
lemma act_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (v : Vec n) : ‖act A v‖ ≤ opN A * ‖v‖ := (toEuclideanLin A).toContinuousLinearMap.le_opNorm v

lemma act_dg {n : Type} [Fintype n] [DecidableEq n] (g : n → ℂ) (v : Vec n) (t : n) : act (diagonal g) v t = g t * v t := by
  rw [act_apply, Finset.sum_eq_single t, diagonal_apply_eq]
  · intro t' _ ht; rw [diagonal_apply_ne _ ht.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
namespace A1
def dl : ℝ := 1 / 2^90
lemma dl_pos : 0 < dl := by unfold dl; positivity
lemma dl_le : dl ≤ 1e-20 := by unfold dl; norm_num
lemma RV_vt (V : T) : RV (vt V) := RV.smul _ fun s => by show (starRingEnd ℂ) ((T.ev V (β1 z0 s) : ℤ) : ℂ) = _; simp; rfl
lemma vt_n {V : T} (hw : wf V 8 = true) (h : SS*SS - 2^104 ≤ ip V V ∧ ip V V ≤ SS*SS + 2^104) : |‖vt V‖^2 - 1| ≤ dl := by
  have e : ‖vt V‖^2 = Sr⁻¹^2 * (ip V V : ℤ) := by
    unfold vt; rw [norm_smul, mul_pow, nsq1 V hw, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr Sr_pos.le)]
  obtain ⟨h1, h2⟩ := h
  have h1' : ((SS*SS - 2^104 : ℤ):ℝ) ≤ (ip V V : ℤ) := by exact_mod_cast h1
  have h2' : ((ip V V : ℤ):ℝ) ≤ ((SS*SS + 2^104 : ℤ):ℝ) := by exact_mod_cast h2
  push_cast [SS_r] at h1' h2'
  have S0 := Sr_pos
  have k : ‖vt V‖^2 - 1 = Sr⁻¹^2 * ((ip V V : ℤ) - Sr*Sr) := by rw [e]; field_simp
  rw [k, abs_mul, abs_of_nonneg (by positivity)]
  have : |((ip V V : ℤ):ℝ) - Sr*Sr| ≤ 2^104 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
  unfold Sr dl; norm_num
lemma act_vt (e : OE) (he : e.ok 8) (V : T) : act (e.den o1 dc1) (vt V) = ((Sr⁻¹ : ℝ):ℂ) • tv1 (β1 z0) (e.run V) := by
  unfold vt; rw [act_vsmul, act_den (β1_BM z0) e he]
lemma vt_r {V : T} {e : ℤ} (h : small (rV e V) 8 (2^210) = true) : ‖act h0 (vt V) - ((e / Sr : ℝ):ℂ) • vt V‖ ≤ dl := by
  obtain ⟨a, b⟩ := small_spec h
  have e1 : act h0 (vt V) - ((e / Sr : ℝ):ℂ) • vt V = ((Sr⁻¹^2 : ℝ):ℂ) • tv1 (β1 z0) (rV e V) := by
    unfold h0 rV; rw [← den_hO, act_vt _ ok_hO, tv1_ad, tv1_sm, tv1_sm]; unfold vt
    have : ((SS:ℤ):ℂ) = ((Sr:ℝ):ℂ) := by rw [← SS_r]; push_cast; rfl
    have S0 : ((Sr:ℝ):ℂ) ≠ 0 := by exact_mod_cast Sr_pos.ne'
    rw [this, smul_add, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    · push_cast; field_simp
    · push_cast; field_simp
  rw [e1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖tv1 (β1 z0) (rV e V)‖ ≤ 2^105 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [nsq1 _ a]
    have : ((ip (rV e V) (rV e V) : ℤ):ℝ) ≤ ((2^210 : ℤ):ℝ) := by exact_mod_cast b
    refine this.trans (le_of_eq ?_); norm_num
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  unfold Sr dl; norm_num
/-- the sector of a tree -/
lemma vt_sup {V : T} {a b : ℕ} (h : (wf V 8 && pd V ue a && pd V uo b) = true) (s : U1) (hs : vt V s ≠ 0) : nup (s ()) = a ∧ ndn (s ()) = b := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hs' : T.ev V (β1 z0 s) ≠ 0 := fun h0 => hs (by show _ * ((T.ev V (β1 z0 s) : ℤ):ℂ) = 0; rw [h0]; simp)
  have a1 := pd_spec 8 V h1 _ _ h2 _ hs'
  have a2 := pd_spec 8 V h1 _ _ h3 _ hs'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2
  unfold ue β1 at a1; unfold uo β1 at a2
  have m0 : md 0 = (0,true) := by decide
  have m1 : md 1 = (0,false) := by decide
  have m2 : md 2 = (1,true) := by decide
  have m3 : md 3 = (1,false) := by decide
  have m4 : md 4 = (2,true) := by decide
  have m5 : md 5 = (2,false) := by decide
  have m6 : md 6 = (3,true) := by decide
  have m7 : md 7 = (3,false) := by decide
  simp [m0, m1, m2, m3, m4, m5, m6, m7] at a1 a2
  unfold nup ndn; rw [Finset.card_filter, Finset.card_filter, s4, s4]
  exact ⟨a1, a2⟩
lemma SN_nd {N : ℕ} {w : Vec U1} (h : SN N w) : (ev w nd).re = N * ‖w‖^2 := by
  have : act nd w = ((N:ℝ):ℂ) • w := by
    ext s; unfold nd; rw [act_apply, Finset.sum_eq_single s, diagonal_apply_eq, PiLp.smul_apply, smul_eq_mul]
    · by_cases h0 : w s = 0
      · rw [h0]; simp
      · rw [h s h0]; simp
    · intro t _ ht; rw [diagonal_apply_ne _ ht.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold ev; rw [this, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
lemma disj {v w : Vec U1} (h : ∀ s, v s ≠ 0 → w s = 0) : (inner ℂ v w : ℂ) = 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun s _ => ?_
  rw [RCLike.inner_apply]; by_cases h0 : v s = 0
  · rw [h0]; simp
  · rw [h s h0, zero_mul]
lemma SN2 : SN 2 (vt V2) := fun s hs => by have := vt_sup ckV2 s hs; rw [nocc_ud, this.1, this.2]
lemma SN4 : SN 4 (vt V4) := fun s hs => by have := vt_sup ckV4 s hs; rw [nocc_ud, this.1, this.2]
lemma pos2 (w : Vec U1) (h : SN 2 w) : (e2 + 0.01804) * ‖w‖^2 ≤ (ev w h0).re + ‖(inner ℂ (vt V2) w : ℂ)‖^2 := by
  have a := posP w
  rw [SN_nd h, disj (v := vt V4) (w := w) (fun s hs => by by_contra h1; have := h s h1; rw [SN4 s hs] at this; omega)] at a
  norm_num at a; linarith
lemma pos4 (w : Vec U1) (h : SN 4 w) : (e4 + 0.01804) * ‖w‖^2 ≤ (ev w h0).re + ‖(inner ℂ (vt V4) w : ℂ)‖^2 := by
  have a := posP w
  rw [SN_nd h, disj (v := vt V2) (w := w) (fun s hs => by by_contra h1; have := h s h1; rw [SN2 s hs] at this; omega)] at a
  norm_num at a; linarith
/-- an exact eigenvector lies in the spin sector of the approximate one -/
lemma sup_near {N a : ℕ} {e E : ℝ} {x v : Vec U1} (A : ∀ w, SN N w → (e + 0.01804) * ‖w‖^2 ≤ (ev w h0).re + ‖(inner ℂ x w : ℂ)‖^2)
    (hx : ∀ s, x s ≠ 0 → nup (s ()) = a) (hv : SN N v) (he : act h0 v = (E:ℂ) • v) (d : |E - e| ≤ 8 * dl) (s : U1) (hs : v s ≠ 0) : nup (s ()) = a := by
  by_contra hc
  let f : ℕ × ℕ → ℂ := fun p => if p.1 = a then 0 else 1
  let P : Matrix U1 U1 ℂ := diagonal fun s => f (cc2 s)
  have cm : h0 * P = P * h0 := (hRaw_cons o1 ()).h f
  have Pa : ∀ t, act P v t = f (cc2 t) * v t := fun t => act_dg _ v t
  have h1 : SN N (act P v) := fun t ht => hv t fun h0 => ht (by rw [Pa, h0, mul_zero])
  have h2 : act h0 (act P v) = (E:ℂ) • act P v := by rw [← act_mul, cm, act_mul, he, act_vsmul]
  have h3 : (inner ℂ x (act P v) : ℂ) = 0 := disj fun t ht => by rw [Pa, cc2_nocc]; show (if nup (t ()) = a then (0:ℂ) else 1) * _ = 0; rw [if_pos (hx t ht), zero_mul]
  have h4 := A _ h1
  have h5 : (ev (act P v) h0).re = E * ‖act P v‖^2 := by unfold ev; rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
  rw [h3, h5, norm_zero] at h4
  have h6 : ‖act P v‖^2 ≤ 0 := by
    have := (abs_le.mp d).2; have := dl_le; have h7 := sq_nonneg ‖act P v‖
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_right (show (0.018:ℝ) ≤ e + 0.01804 - E by linarith) h7
    linarith
  have h7 : act P v = 0 := by rw [← norm_eq_zero]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h6 (sq_nonneg _))
  have h8 := Pa s
  rw [h7, cc2_nocc] at h8
  have h9 : f (nup (s ()), ndn (s ())) = 1 := if_neg hc
  rw [h9, one_mul] at h8; exact hs h8.symm
end A1
end FH.HX
#print axioms FH.HX.A1.sup_near
#print axioms FH.HX.A1.vt_r
