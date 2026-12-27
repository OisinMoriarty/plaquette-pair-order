/-
FH.HX_A1n: Lemma A.1, items 3 to 5: the entries `v_{a'b',ab}` for the exact ground vectors, within `1e-17` of certified rational values.
-/
import FH.HX_A1m

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev
open scoped ComplexConjugate

def tlv (V : T) : Vec Loc := WithLp.toLp 2 fun s => ((T.ev V (β1 z0 fun _ => s) : ℤ) : ℂ)
def VV (a : Bool) : T := if a then V4 else V2
def xa (a : Bool) : Vec Loc := ((Sr⁻¹ : ℝ) : ℂ) • tlv (VV a)
lemma VV_wf (a : Bool) : wf (VV a) 8 = true := by cases a; exact wfV2; exact wfV4
lemma norm_up1 (w : Vec Loc) : ‖up1 w‖ = ‖w‖ := by
  have := inner_up1 w w; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h : ‖up1 w‖^2 = ‖w‖^2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
lemma xa_n (a : Bool) : ‖xa a‖ ≤ 1.1 := by
  rw [← norm_up1]; cases a
  · exact vt_le (vt_n wfV2 ckN2)
  · exact vt_le (vt_n wfV4 ckN4)
lemma tp_tl (V V' : T) (h : wf V 8 = true) (h' : wf V' 8 = true) : tp (tlv V) (tlv V') = tv1 β2 (tn V V') := by
  ext s; show ((_ : ℤ) : ℂ) * ((_ : ℤ) : ℂ) = ((_ : ℤ) : ℂ)
  rw [ev_tn 8 V V' h, ev_congr 8 V h (f := β2 s) (g := β1 z0 fun _ => s false), ev_congr 8 V' h' (f := fun i => β2 s (i+8)) (g := β1 z0 fun _ => s true)]
  · push_cast; rfl
  · intro i hi; unfold β1 β2; rw [if_pos (by omega), if_pos hi, md_add]; simp
  · intro i hi; unfold β1 β2; rw [if_pos (by omega), if_pos hi]; simp [show ¬ 8 ≤ i by omega]
/-- `W` on the approximate vectors -/
def bt (r : ℝ) (a b : Bool) : Vec Bq := act (Wop Local.o2 r false true) (tp (xa a) (xa b))
def Wt (i : Bool) (a b : Bool) : T := (if i then OE.W1 else OE.W0).run (tn (VV a) (VV b))
lemma bt_eq (r : ℝ) (a b : Bool) : bt r a b = ((Sr⁻¹^2 : ℝ):ℂ) • ((1/4:ℂ) • tv1 β2 (Wt false a b) + ((r / Real.sqrt 8 : ℝ):ℂ) • tv1 β2 (Wt true a b)) := by
  unfold bt xa Wt; rw [tp_smul, act_vsmul, tp_tl _ _ (VV_wf a) (VV_wf b), den_W, act_add, act_smul, act_smul, act_den β2_BM _ ok_W0, act_den β2_BM _ ok_W1]
  congr 1; push_cast; ring
lemma cW_le {r : ℝ} (h : |r / Real.sqrt 8| ≤ 1/1000) : cW r ≤ 64 := by
  have t : ∀ i j, ‖(Tm r i j : ℂ)‖ ≤ 1 := fun i j => by
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold Tm
    obtain ⟨h1, h2⟩ := abs_le.mp h
    rw [abs_le]; constructor <;> split_ifs <;> linarith
  unfold cW
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (t i j) (by norm_num)).trans ?_
  simp; norm_num
lemma tp_diff (u v u' v' : Vec Loc) : ‖tp u v - tp u' v'‖ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
  have : tp u v - tp u' v' = tp (u - u') v + tp u' (v - v') := by
    ext s; show u _ * v _ - u' _ * v' _ = (u _ - u' _) * v _ + u' _ * (v _ - v' _); ring
  rw [this, ← norm_tp, ← norm_tp]; exact norm_add_le _ _
lemma nv_le {t : T} {k : ℕ} (h : small t 16 (2^(2*k)) = true) : ‖tv1 β2 t‖ ≤ 2^k := by
  obtain ⟨a, b⟩ := small_spec h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [nsq2 _ a]
  have : ((ip t t : ℤ):ℝ) ≤ ((2^(2*k) : ℤ):ℝ) := by exact_mod_cast b
  refine this.trans (le_of_eq ?_); rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul, mul_comm]
/-- total number on a tree with a fixed number of occupied levels -/
lemma num_tr {Z : T} {N : ℕ} (hw : wf Z 16 = true) (h : pd Z al N = true) (s : Bq) (hs : tv1 β2 Z s ≠ 0) : nocc (s false) + nocc (s true) = N := by
  have hs' : T.ev Z (β2 s) ≠ 0 := fun h0 => hs (by show ((T.ev Z (β2 s) : ℤ):ℂ) = 0; rw [h0]; simp)
  have a := pd_spec 16 Z hw _ _ h _ hs'
  have b := Finset.sum_range_add (fun i => if al i = true ∧ β2 s i = true then 1 else 0) 8 8
  have a' : ∑ i ∈ Finset.range (8+8), (if al i = true ∧ β2 s i = true then 1 else 0) = N := a
  rw [← a', b, nocc_sum, nocc_sum]
  have c1 : ∀ i ∈ Finset.range 8, (if s false (md i) = true then 1 else 0) = if al i = true ∧ β2 s i = true then 1 else 0 := fun i hi => by
    have hi := Finset.mem_range.mp hi
    have : β2 s i = s false (md i) := by unfold β2; rw [if_pos (by omega), decide_eq_false (by omega)]
    rw [this]; exact if_congr ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩ rfl rfl
  have c2 : ∀ i ∈ Finset.range 8, (if s true (md i) = true then 1 else 0) = if al (8+i) = true ∧ β2 s (8+i) = true then 1 else 0 := fun i hi => by
    have hi := Finset.mem_range.mp hi
    have : β2 s (8+i) = s true (md i) := by unfold β2; rw [if_pos (by omega), decide_eq_true (by omega), add_comm 8 i, md_add]
    rw [this]; exact if_congr ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩ rfl rfl
  rw [Finset.sum_congr rfl c1, Finset.sum_congr rfl c2]
def EE (D : Local) (a : Bool) : ℝ := if a then D.E4 else D.E2
def een (a : Bool) : ℤ := if a then eN4 else eN2
def na (a : Bool) : ℕ := if a then 4 else 2
lemma A_tr (D : Local) {a b : Bool} {Z : T} (hw : wf Z 16 = true) (h : pd Z al (na a + na b) = true) :
    act (A2p D) (tv1 β2 Z) = tv1 β2 (OE.H2.run Z) - ((EE D a + EE D b : ℝ):ℂ) • tv1 β2 Z := by
  have dg : ∀ x : Bool, (emb x (diagonal fun s => ((nocc s : ℂ) - 2)) : Matrix Bq Bq ℂ) = diagonal fun s => ((nocc (s x) : ℂ) - 2) := fun x => by
    refine mat_ext fun v => ?_; ext s; rw [act_emb, act_dg, Finset.sum_eq_single (s x), diagonal_apply_eq, Function.update_eq_self]
    · intro t _ ht; rw [diagonal_apply_ne _ ht.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e : A2p D = (hRaw Local.o2 false + hRaw Local.o2 true) - ((2 * D.E2 : ℝ):ℂ) • 1 - (D.muAt:ℂ) • (diagonal fun s : Bq => ((nocc (s false) : ℂ) - 2) + ((nocc (s true) : ℂ) - 2)) := by
    unfold A2p Local.hx; rw [dg, dg, ← diagonal_add]; push_cast; module
  rw [e, act_sub, act_sub, act_smul, act_smul, act_one, ← den_H2, act_den β2_BM _ ok_H2, sub_sub]
  congr 1; ext s
  show ((2 * D.E2 : ℝ):ℂ) * tv1 β2 Z s + (D.muAt:ℂ) * act _ (tv1 β2 Z) s = _ * tv1 β2 Z s
  rw [act_dg]
  by_cases h0 : tv1 β2 Z s = 0
  · rw [h0]; simp
  · have := num_tr hw h s h0
    have h1 : ((nocc (s false) : ℂ) - 2) + ((nocc (s true) : ℂ) - 2) = ((na a : ℂ) + na b) - 4 := by rw [← Nat.cast_add (R := ℂ) (na a), ← this]; push_cast; ring
    rw [h1, ← mul_assoc, ← add_mul]; congr 1; unfold Local.muAt EE na; cases a <;> cases b <;> simp <;> ring

section val
variable {D : Local} {σ : ℝ} (hO : One D σ) (hr : |D.r / Real.sqrt 8| ≤ 1/1000)
include hO hr
lemma lv_near (a : Bool) : ‖lvv D a - (σ:ℂ) • xa a‖ ≤ 800 * dl := by
  rw [← norm_up1]; cases a
  · exact hO.c2
  · exact hO.c4
omit hr in
lemma lv_one (a : Bool) : ‖lvv D a‖ = 1 := by
  have h' : ‖lvv D a‖^2 = 1 := by have := nsq_of (v := lvv D a) (k := 1) (by rw [inner_o hO, if_pos rfl]; simp); rw [this]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h'
lemma W_le' (v : Vec Bq) : ‖act (Wop Local.o2 D.r false true) v‖ ≤ 64 * ‖v‖ :=
  (act_le _ _).trans (mul_le_mul_of_nonneg_right ((Wop_le (fun a b h => by revert a b; decide) _ _ _).trans (cW_le hr)) (norm_nonneg _))
lemma bv_n (a b : Bool) : ‖bv D a b‖ ≤ 64 := by
  have := W_le' hO hr (tp (lvv D a) (lvv D b)); rwa [norm_tp, lv_one hO, lv_one hO, mul_one, mul_one] at this
lemma bv_near (a b : Bool) : ‖bv D a b - bt D.r a b‖ ≤ 110000 * dl := by
  have s : (σ:ℂ) * (σ:ℂ) = 1 := by rw [← Complex.ofReal_mul]; rcases hO.sg with h | h <;> rw [h] <;> norm_num
  have e : bt D.r a b = act (Wop Local.o2 D.r false true) (tp ((σ:ℂ) • xa a) ((σ:ℂ) • xa b)) := by rw [tp_smul, s, one_smul]; rfl
  have sn : ‖(σ:ℂ) • xa a‖ ≤ 1.1 := by rw [norm_smul, Complex.norm_real, show ‖σ‖ = 1 by rcases hO.sg with h | h <;> rw [h] <;> simp, one_mul]; exact xa_n a
  have d := tp_diff (lvv D a) (lvv D b) ((σ:ℂ) • xa a) ((σ:ℂ) • xa b)
  rw [lv_one hO, mul_one] at d
  have d2 := mul_le_mul sn (lv_near hO hr b) (norm_nonneg _) (by norm_num)
  have d1 := lv_near hO hr a
  have l := W_le' hO hr (tp (lvv D a) (lvv D b) - tp ((σ:ℂ) • xa a) ((σ:ℂ) • xa b))
  have : bv D a b - bt D.r a b = act (Wop Local.o2 D.r false true) (tp (lvv D a) (lvv D b) - tp ((σ:ℂ) • xa a) ((σ:ℂ) • xa b)) := by
    rw [e, sub_eq_add_neg (tp _ _), act_vadd, ← neg_one_smul ℂ (tp ((σ:ℂ) • xa a) _), act_vsmul, neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [this]; have := dl_pos; linarith
/-- **the entry (A3) within `1e-17`** -/
theorem val {a' b' a b : Bool} {Z0 Z1 : T} (h0 : small (rs0 (een a + een b) Z0 (VV a) (VV b)) 16 (2^220) = true) (h1 : small (rs1 (een a + een b) Z1 (VV a) (VV b)) 16 (2^220) = true)
    (z0 : (small Z0 16 (2^214) && pd Z0 al (na a + na b)) = true) (z1 : (small Z1 16 (2^214) && pd Z1 al (na a + na b)) = true)
    (w0 : wf (Wt false a' b') 16 = true) (w1 : wf (Wt true a' b') 16 = true) :
    ‖D.vEnt a' b' a b + ((Sr⁻¹^3 * (1/4 * (ip (Wt false a' b') Z0 : ℤ) + (D.r / Real.sqrt 8) * (1/4 * (ip (Wt false a' b') Z1 : ℤ) + (ip (Wt true a' b') Z0 : ℤ)) + (D.r / Real.sqrt 8)^2 * (ip (Wt true a' b') Z1 : ℤ)) : ℝ):ℂ)‖ ≤ 1e-17 := by
  set l := D.r / Real.sqrt 8 with hl
  rw [Bool.and_eq_true] at z0 z1
  obtain ⟨wz0, -⟩ := small_spec z0.1; obtain ⟨wz1, -⟩ := small_spec z1.1
  set z : Vec Bq := ((Sr⁻¹:ℝ):ℂ) • (tv1 β2 Z0 + (l:ℂ) • tv1 β2 Z1) with hz
  have S0 := Sr_pos
  have Sc : ((Sr:ℝ):ℂ) ≠ 0 := by exact_mod_cast S0.ne'
  have ln : ‖(l:ℂ)‖ ≤ 1/1000 := by rw [Complex.norm_real]; exact hr
  have zn : ‖z‖ ≤ 256 := by
    have n0 := nv_le (k := 107) z0.1; have n1 := nv_le (k := 107) z1.1
    rw [hz, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖tv1 β2 Z0 + (l:ℂ) • tv1 β2 Z1‖ ≤ 2^107 + 1/1000 * 2^107 := (norm_add_le _ _).trans (add_le_add n0 (by rw [norm_smul]; exact mul_le_mul ln n1 (norm_nonneg _) (by norm_num)))
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    unfold Sr; norm_num
  -- the residual
  set Er := (EE D a + EE D b) - ((een a + een b : ℤ):ℝ) / Sr with hEr
  have Er_le : |Er| ≤ 16 * dl := by
    have k : ∀ c, |EE D c - (een c : ℝ) / Sr| ≤ 8 * dl := fun c => by cases c; exact hO.hE2; exact hO.hE4
    have : Er = (EE D a - (een a : ℝ) / Sr) + (EE D b - (een b : ℝ) / Sr) := by rw [hEr]; push_cast; ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith [k a, k b])
  have res : act (A2p D) z - bt D.r a b = ((Sr⁻¹^2:ℝ):ℂ) • ((1/4:ℂ) • tv1 β2 (rs0 (een a + een b) Z0 (VV a) (VV b)) + (l:ℂ) • tv1 β2 (rs1 (een a + een b) Z1 (VV a) (VV b))) - (Er:ℂ) • z := by
    rw [hz, act_vsmul, act_vadd, act_vsmul, A_tr D wz0 z0.2, A_tr D wz1 z1.2, bt_eq, ← hl]
    unfold rs0 rs1; rw [tv1_ad, tv1_ad, tv1_ad, tv1_sm, tv1_ad, tv1_sm, tv1_sm, tv1_sm, tv1_sm, tv1_sm, tv1_sm]
    have : ((SS:ℤ):ℂ) = ((Sr:ℝ):ℂ) := by rw [← SS_r]; push_cast; rfl
    have q0 : (OE.W0.run (tn (VV a) (VV b))) = Wt false a b := rfl
    have q1 : (OE.W1.run (tn (VV a) (VV b))) = Wt true a b := rfl
    rw [this, hEr, q0, q1]
    generalize tv1 β2 (Wt false a b) = X0; generalize tv1 β2 (Wt true a b) = X1
    generalize tv1 β2 (OE.H2.run Z0) = H0; generalize tv1 β2 (OE.H2.run Z1) = H1
    generalize tv1 β2 Z0 = Y0; generalize tv1 β2 Z1 = Y1
    generalize EE D a + EE D b = E'
    generalize (een a + een b) = e'
    ext s
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    push_cast; field_simp; ring
  have rn : ‖act (A2p D) z - bt D.r a b‖ ≤ 5000 * dl := by
    have n0 := nv_le (k := 110) h0; have n1 := nv_le (k := 110) h1
    rw [res]; refine (norm_sub_le _ _).trans ?_
    have a1 : ‖(Er:ℂ) • z‖ ≤ 16 * dl * 256 := by rw [norm_smul, Complex.norm_real]; exact mul_le_mul Er_le zn (norm_nonneg _) (by have := dl_pos; positivity)
    have a2 : ‖((Sr⁻¹^2:ℝ):ℂ) • ((1/4:ℂ) • tv1 β2 (rs0 (een a + een b) Z0 (VV a) (VV b)) + (l:ℂ) • tv1 β2 (rs1 (een a + een b) Z1 (VV a) (VV b)))‖ ≤ dl := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : ‖(1/4:ℂ) • tv1 β2 (rs0 (een a + een b) Z0 (VV a) (VV b)) + (l:ℂ) • tv1 β2 (rs1 (een a + een b) Z1 (VV a) (VV b))‖ ≤ 1/4 * 2^110 + 1/1000 * 2^110 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; exact mul_le_mul (by norm_num) n0 (norm_nonneg _) (by norm_num)
        · rw [norm_smul]; exact mul_le_mul ln n1 (norm_nonneg _) (by norm_num)
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
      unfold Sr dl; norm_num
    have := dl_pos; linarith
  -- the scalar product
  have ips : (inner ℂ (bt D.r a' b') z : ℂ) = ((Sr⁻¹^3 * (1/4 * (ip (Wt false a' b') Z0 : ℤ) + l * (1/4 * (ip (Wt false a' b') Z1 : ℤ) + (ip (Wt true a' b') Z0 : ℤ)) + l^2 * (ip (Wt true a' b') Z1 : ℤ)) : ℝ):ℂ) := by
    rw [bt_eq, hz, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner2 _ _ w0 wz0, inner2 _ _ w0 wz1, inner2 _ _ w1 wz0, inner2 _ _ w1 wz1, ← hl]
    simp only [Complex.conj_ofReal]
    rw [show conj (1/4:ℂ) = 1/4 by rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; ring, Complex.conj_ofReal]]
    push_cast; ring
  rw [← ips, vEnt_R]
  obtain ⟨-, r2, -, -⟩ := R_alg hO
  have key : -(inner ℂ (bv D a' b') (act (Rp2 D) (bv D a b)) : ℂ) + inner ℂ (bt D.r a' b') z = -(inner ℂ (bv D a' b') (act (Rp2 D) (bv D a b - act (A2p D) z)) : ℂ) - inner ℂ (bv D a' b' - bt D.r a' b') z := by
    have e1 : act (Rp2 D) (bv D a b - act (A2p D) z) = act (Rp2 D) (bv D a b) - (z - act (P2 D) z) := by
      rw [sub_eq_add_neg, act_vadd, ← neg_one_smul ℂ (act (A2p D) z), act_vsmul, neg_one_smul, ← act_mul, r2, act_sub, act_one, ← sub_eq_add_neg]
    have e2 : (inner ℂ (bv D a' b') (act (P2 D) z) : ℂ) = 0 := by rw [← inner_act, P2_star, P_bv hO, inner_zero_left]
    rw [e1, inner_sub_right, inner_sub_right, e2, inner_sub_left]; ring
  rw [key]
  have n1 : ‖bv D a b - act (A2p D) z‖ ≤ 115000 * dl := by
    have : bv D a b - act (A2p D) z = (bv D a b - bt D.r a b) - (act (A2p D) z - bt D.r a b) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith [bv_near hO hr a b])
  have n2 : ‖act (Rp2 D) (bv D a b - act (A2p D) z)‖ ≤ 115000 * dl / 0.018 := (R_le hO _).trans (by gcongr)
  have n3 := (norm_inner_le_norm (𝕜 := ℂ) (bv D a' b') (act (Rp2 D) (bv D a b - act (A2p D) z))).trans (mul_le_mul (bv_n hO hr a' b') n2 (norm_nonneg _) (by norm_num))
  have n4 := (norm_inner_le_norm (𝕜 := ℂ) (bv D a' b' - bt D.r a' b') z).trans (mul_le_mul (bv_near hO hr a' b') zn (norm_nonneg _) (by have := dl_pos; positivity))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add n3 n4).trans ?_
  unfold dl; norm_num
end val
end FH.HX
#print axioms FH.HX.val
