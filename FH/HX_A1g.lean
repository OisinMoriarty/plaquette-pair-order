/-
FH.HX_A1g: one plaquette (Lemma A.1, item 1): positivity of the shifted Hamiltonian from the certificate, and the distance of the exact ground
vectors from the approximate ones.
-/
import FH.HX_A1p
import FH.HX_Fam

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR
open T hiding ev

section num
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
lemma sig_sq (s : S → Loc) (x : S) (m : LMode) : sig o s x m * sig o s x m = 1 := by
  have sg1 : ∀ k, sgn k * sgn k = 1 := fun k => by unfold sgn; rw [← mul_pow]; norm_num
  unfold sig; rw [mul_mul_mul_comm, sg1, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun y _ => ?_; split_ifs
  · exact sg1 _
  · norm_num
lemma num_diag (x : S) (m : LMode) : (cOp o x m)ᴴ * cOp o x m = diagonal fun s => if s x m = true then 1 else 0 := by
  refine mat_ext fun v => ?_
  ext s; rw [act_mul, act_cd, act_c, st_self, st_st, sig_st, act_apply, Finset.sum_eq_single s, diagonal_apply_eq]
  · by_cases h : s x m = true
    · rw [if_pos h, if_pos h, if_neg (by simp), ← mul_assoc, sig_sq, st_eq _ _ _ h]
    · rw [if_neg h, if_neg h, zero_mul]
  · intro t _ ht; rw [diagonal_apply_ne _ ht.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end num
def nd : Matrix U1 U1 ℂ := diagonal fun s => (nocc (s ()) : ℂ)
lemma nocc_sum (s : Loc) : nocc s = ∑ i ∈ Finset.range 8, if s (md i) = true then 1 else 0 := by
  unfold nocc; rw [Finset.card_filter]
  symm; refine Finset.sum_bij (fun i _ => md i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj e; replace e : md i = md j := e; have := md_mord i (Finset.mem_range.mp hi); rw [e, md_mord j (Finset.mem_range.mp hj)] at this; exact this.symm
  · intro m _; exact ⟨mord m, Finset.mem_range.mpr (mord_lt m), md_of m⟩
lemma den_N8 : OE.N8.den o1 dc1 = nd := by
  have h : ∀ k, (OE.nn k).den o1 dc1 = diagonal fun s : U1 => if s () (md k) = true then (1:ℂ) else 0 := fun k => num_diag () (md k)
  unfold OE.N8 OE.ad4; rw [OE.den_ad, OE.den_ad, OE.den_ad, OE.den_ad, OE.den_ad, OE.den_ad, OE.den_ad, h, h, h, h, h, h, h, h]
  simp only [diagonal_add]; unfold nd; congr 1; funext s; rw [nocc_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
lemma ok_N8 : OE.N8.ok 8 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ev_add' {n : Type} [Fintype n] [DecidableEq n] (v : Vec n) (A B : Matrix n n ℂ) : (ev v (A + B)).re = (ev v A).re + (ev v B).re := by unfold ev; rw [act_add, inner_add_right, Complex.add_re]
lemma ev_sm' {n : Type} [Fintype n] [DecidableEq n] (v : Vec n) (z : ℤ) (A : Matrix n n ℂ) : (ev v ((z:ℂ) • A)).re = (z:ℝ) * (ev v A).re := by
  unfold ev; rw [act_smul, inner_smul_right]; simp
lemma ev_one' {n : Type} [Fintype n] [DecidableEq n] (v : Vec n) : (ev v (1 : Matrix n n ℂ)).re = ‖v‖^2 := by
  have := ev_self v (1 : Matrix n n ℂ); rwa [conjTranspose_one, one_mul, act_one] at this
namespace A1
def Sr : ℝ := 2^100
lemma SS_r : ((SS:ℤ):ℝ) = Sr := by unfold SS Sr; norm_num
def e2 : ℝ := eN2 / Sr
def e4 : ℝ := eN4 / Sr
/-- approximate ground vectors -/
def vt (V : T) : Vec U1 := ((Sr⁻¹ : ℝ) : ℂ) • tv1 (β1 z0) V
abbrev h0 : Matrix U1 U1 ℂ := hRaw o1 ()
lemma small_spec {t : T} {N : ℕ} {b : ℤ} (h : small t N b = true) : wf t N = true ∧ ip t t ≤ b := by
  unfold small at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
lemma gr_pos (L : List T) (h : wL L = true) (w : Vec U1) : 0 ≤ (ev w (mt (gr L))).re := by
  induction L with
  | nil =>
    show 0 ≤ (ev w (mt o)).re
    have : mt o = ((0:ℤ):ℂ) • (1 : Matrix U1 U1 ℂ) := by ext s s'; show ((0:ℤ):ℂ) = _; simp
    rw [this, ev_sm']; simp
  | cons v L ih =>
    have h' : (wf v 8 && wL L) = true := h
    rw [Bool.and_eq_true] at h'
    show 0 ≤ (ev w (mt (ad (tn v v) (gr L)))).re
    rw [mt_ad, ev_add', ev_mt_tn v h'.1, Complex.ofReal_re]; have := ih h'.2; positivity
lemma LT_pos (w : Vec U1) : 0 ≤ (ev w (mt LT)).re := by
  have pos2 : ∀ t u, 0 ≤ (ev w (mt t)).re → 0 ≤ (ev w (mt u)).re → 0 ≤ (ev w (mt (ad t u))).re := fun t u a b => by rw [mt_ad, ev_add']; exact add_nonneg a b
  have an : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun {a b} h => by cases a <;> cases b <;> simp_all
  obtain ⟨a, b⟩ := an ckL
  obtain ⟨a0, a1⟩ := an a; obtain ⟨b0, b1⟩ := an b
  obtain ⟨a00, a01⟩ := an a0; obtain ⟨a10, a11⟩ := an a1; obtain ⟨b00, b01⟩ := an b0; obtain ⟨b10, b11⟩ := an b1
  exact pos2 _ _ (pos2 _ _ (pos2 _ _ (pos2 _ _ (gr_pos _ (an a00).1 w) (gr_pos _ (an a00).2 w)) (pos2 _ _ (gr_pos _ (an a01).1 w) (gr_pos _ (an a01).2 w)))
      (pos2 _ _ (pos2 _ _ (gr_pos _ (an a10).1 w) (gr_pos _ (an a10).2 w)) (pos2 _ _ (gr_pos _ (an a11).1 w) (gr_pos _ (an a11).2 w))))
    (pos2 _ _ (pos2 _ _ (pos2 _ _ (gr_pos _ (an b00).1 w) (gr_pos _ (an b00).2 w)) (pos2 _ _ (gr_pos _ (an b01).1 w) (gr_pos _ (an b01).2 w)))
      (pos2 _ _ (pos2 _ _ (gr_pos _ (an b10).1 w) (gr_pos _ (an b10).2 w)) (pos2 _ _ (gr_pos _ (an b11).1 w) (gr_pos _ (an b11).2 w))))
lemma wfV2 : wf V2 8 = true := by have h := ckV2; simp only [Bool.and_eq_true] at h; exact h.1.1
lemma wfV4 : wf V4 8 = true := by have h := ckV4; simp only [Bool.and_eq_true] at h; exact h.1.1
lemma Sr_pos : 0 < Sr := by unfold Sr; positivity
lemma ov_vt {V : T} (w : Vec U1) : ‖(inner ℂ (tv1 (β1 z0) V) w : ℂ)‖^2 = Sr^2 * ‖(inner ℂ (vt V) w : ℂ)‖^2 := by
  unfold vt; rw [inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr Sr_pos.le)]
  have := Sr_pos; field_simp
/-- **the certificate**: `h - e₂ - 0.01804 - μ(n-2) + |v₂⟩⟨v₂| + |v₄⟩⟨v₄| ≥ 0` -/
theorem posP (w : Vec U1) : (e2 + 0.01804) * ‖w‖^2 + (e4 - e2) / 2 * ((ev w nd).re - 2 * ‖w‖^2) ≤ (ev w h0).re + ‖(inner ℂ (vt V2) w : ℂ)‖^2 + ‖(inner ℂ (vt V4) w : ℂ)‖^2 := by
  obtain ⟨a, b⟩ := small_spec ckP
  have f := ev_mt_le _ a w
  have g : Real.sqrt (ip (ad Mt (sm (-2^121) LT)) (ad Mt (sm (-2^121) LT)) : ℤ) ≤ 2^175 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : ((ip (ad Mt (sm (-2^121) LT)) (ad Mt (sm (-2^121) LT)) : ℤ) : ℝ) ≤ ((2^350 : ℤ):ℝ) := by exact_mod_cast b
    refine this.trans (le_of_eq ?_); rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul]
  have f' := (neg_abs_le _).trans' (neg_le_neg (f.trans (mul_le_mul_of_nonneg_right g (sq_nonneg ‖w‖))))
  have l := LT_pos w
  have e : mt (ad Mt (sm (-2^121) LT)) = ((2*SS*SS : ℤ):ℂ) • h0 + ((-(2*SS*(eN2+gN)) + 2*SS*(eN4-eN2) : ℤ):ℂ) • 1 + (((-(SS*(eN4-eN2)) : ℤ):ℂ) • nd + ((2:ℤ):ℂ) • (mt (tn V2 V2) + mt (tn V4 V4))) + ((-2^121 : ℤ):ℂ) • mt LT := by
    unfold Mt; rw [mt_ad, mt_ad, mt_ad, mt_ad, mt_sm, mt_sm, mt_sm, mt_sm, mt_sm, mt_ad, mt_run _ ok_hO, mt_run _ ok_N8, mt_ID, mul_one, mul_one, den_hO, den_N8]
  rw [e] at f'
  simp only [ev_add', ev_sm', ev_one'] at f'
  rw [ev_mt_tn V2 wfV2, ev_mt_tn V4 wfV4, Complex.ofReal_re, Complex.ofReal_re, ov_vt, ov_vt] at f'
  push_cast [SS_r] at f'
  have g1 : (0.01805:ℝ) * Sr - 1 ≤ (gN:ℝ) := by
    have : (1805 * SS - 100000 : ℤ) ≤ gN * 100000 := by unfold gN; have := Int.emod_add_mul_ediv (1805 * SS) 100000; have := Int.emod_lt_of_pos (1805*SS) (show (0:ℤ) < 100000 by norm_num); omega
    have h : ((1805 * SS - 100000 : ℤ):ℝ) ≤ ((gN * 100000 : ℤ):ℝ) := by exact_mod_cast this
    push_cast [SS_r] at h; linarith
  have h2 : (eN2:ℝ) = e2 * Sr := by unfold e2; have := Sr_pos; field_simp
  have h4 : (eN4:ℝ) = e4 * Sr := by unfold e4; have := Sr_pos; field_simp
  rw [h2, h4] at f'
  have s1 : (2:ℝ)^175 = Sr * 2^75 := by unfold Sr; norm_num
  have s2 : (2658455991569831745807614120560689152:ℝ) = Sr * 2^21 := by unfold Sr; norm_num
  rw [s1, s2] at f'
  have s3 : (2:ℝ)^75 ≤ Sr * 1e-7 := by unfold Sr; norm_num
  have s4 : (1:ℝ) ≤ Sr * 1e-7 := by unfold Sr; norm_num
  have S0 := Sr_pos
  generalize (ev w nd).re = nn at *
  generalize (ev w h0).re = hh at *
  generalize (ev w (mt LT)).re = ll at *
  generalize ‖(inner ℂ (vt V2) w : ℂ)‖^2 = a2 at *
  generalize ‖(inner ℂ (vt V4) w : ℂ)‖^2 = a4 at *
  have wn := sq_nonneg ‖w‖
  generalize ‖w‖^2 = W at *
  generalize (gN:ℝ) = G at *
  have k1 : Sr * 2^75 * W ≤ Sr * (Sr * 1e-7) * W := by gcongr
  have k2 : (0.01805 * Sr - Sr * 1e-7) * W ≤ G * W := mul_le_mul_of_nonneg_right (by linarith) wn
  have k3 := mul_le_mul_of_nonneg_left k2 S0.le
  have k4 : 0 ≤ Sr * 2^21 * ll := by positivity
  have fin : 0 ≤ (Sr * (2 * Sr)) * (hh + a2 + a4 - ((e2 + 0.01804) * W + (e4 - e2) / 2 * (nn - 2 * W))) := by
    have k5 : 0 ≤ Sr * Sr * W := by positivity
    clear f g b l e a s3 s4 h2 h4 g1 k2 s1 s2
    linarith
  have := (mul_nonneg_iff_of_pos_left (by positivity : 0 < Sr * (2 * Sr))).mp fin
  linarith
end A1
end FH.HX
#print axioms FH.HX.A1.posP
