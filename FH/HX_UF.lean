/-
FH.HX_UF: `‖e^A‖ ≤ e^c` when the symmetric part of `A` is at most `c`; the two layers; the form bound of the tilted one-layer generator on a torus (`KP_form`): Lemma G.12.
-/
import FH.HX_UE
import FH.HX_H3

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

section expo
variable {n : Type} [Fintype n] [DecidableEq n]
/-- the symmetric part of `A` is at most `c` -/
def Le (A : Matrix n n ℂ) (c : ℝ) : Prop := ∀ v : Vec n, (ev v A).re ≤ c * ‖v‖^2
section N
open FH.AR
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
lemma E_hd (A : Matrix n n ℂ) (t : ℝ) (i j : n) : HasDerivAt (fun t : ℝ => E (t • A) i j) ((A * E (t • A)) i j) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  exact (ent i j).hasFDerivAt.comp_hasDerivAt t h
end N
lemma ev_st (v : Vec n) (A : Matrix n n ℂ) : (ev v Aᴴ).re = (ev v A).re := by
  unfold ev; rw [← inner_act_left, ← inner_conj_symm, Complex.conj_re]
theorem opN_E {A : Matrix n n ℂ} {c : ℝ} (h : Le A c) : opN (E A) ≤ Real.exp c := by
  refine opN_le (Real.exp_pos _).le fun v => ?_
  let w : ℝ → Vec n := fun t => act (E (t • A)) v
  have hw : ∀ t, HasDerivAt (fun t => ‖w t‖^2) (2 * (ev (w t) A).re) t := fun t => by
    have e1 : ∀ i, HasDerivAt (fun t => w t i) (act A (w t) i) t := fun i => by
      have : act A (w t) i = ∑ j, (A * E (t • A)) i j * v j := by show act A (act _ v) i = _; rw [← act_mul, act_apply]
      rw [this]
      have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (E_hd A t i j).mul_const (v j)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_); show act _ v i = _; rw [act_apply]
    have e2 : ∀ i, HasDerivAt (fun t => ‖w t i‖^2) (2 * (Inner.inner ℂ (w t i) (act A (w t) i)).re) t := fun i => by
      have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (e1 i)
      have m := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (e1 i)
      have := (r.mul r).add (m.mul m)
      have q : (fun t => ‖w t i‖^2) = fun t => (w t i).re * (w t i).re + (w t i).im * (w t i).im := by funext t; rw [Complex.sq_norm, Complex.normSq_apply]
      rw [q]; refine this.congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have e3 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => e2 i
    simp only [EuclideanSpace.norm_sq_eq]; refine e3.congr_deriv ?_
    rw [← Finset.mul_sum]; unfold ev; rw [PiLp.inner_apply, Complex.re_sum]
  let f : ℝ → ℝ := fun t => Real.exp (-(2 * c) * t) * ‖w t‖^2
  have hf : ∀ t, HasDerivAt f (Real.exp (-(2 * c) * t) * (-(2*c)) * ‖w t‖^2 + Real.exp (-(2 * c) * t) * (2 * (ev (w t) A).re)) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => Real.exp (-(2 * c) * t)) (Real.exp (-(2 * c) * t) * (-(2*c))) t := by
      have := ((hasDerivAt_id t).const_mul (-(2*c))).exp; simpa using this
    exact a.mul (hw t)
  have an : Antitone f := antitone_of_deriv_nonpos (fun t => (hf t).differentiableAt) fun t => by
    rw [(hf t).deriv]; have := h (w t); have p := Real.exp_pos (-(2 * c) * t)
    nlinarith [mul_le_mul_of_nonneg_left this p.le]
  have k := an (zero_le_one)
  have k0 : f 0 = ‖v‖^2 := by show Real.exp (-(2*c)*0) * ‖act (E ((0:ℝ) • A)) v‖^2 = _; rw [zero_smul, E_zero, act_one]; simp
  have k1 : f 1 = Real.exp (-(2*c)) * ‖act (E A) v‖^2 := by show Real.exp (-(2*c)*1) * ‖act (E ((1:ℝ) • A)) v‖^2 = _; rw [one_smul, mul_one]
  rw [k0, k1] at k
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.exp_nat_mul, show ((2:ℕ):ℝ) * c = 2 * c by norm_num]
  calc _ = Real.exp (2*c) * (Real.exp (-(2*c)) * ‖act (E A) v‖^2) := by rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k (Real.exp_pos _).le
lemma tr_le (A : Matrix n n ℂ) : |A.trace.re| ≤ Fintype.card n * opN A := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold Matrix.trace; refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (opN A) fun i _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ])
  have : ev (EuclideanSpace.single i (1:ℂ)) A = A i i := by
    unfold ev; rw [EuclideanSpace.inner_single_left, act_apply]; simp [Pi.single_apply]
  have h := ev_opN (EuclideanSpace.single i (1:ℂ)) A
  rw [this] at h; simpa using h
lemma Le.sm {A : Matrix n n ℂ} {c : ℝ} (h : Le A c) {t : ℝ} (ht : 0 ≤ t) : Le ((t:ℂ) • A) (t * c) := fun v => by
  rw [ev_smul, Complex.re_ofReal_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h v) ht
lemma Le.ad {A B : Matrix n n ℂ} {c c' : ℝ} (h : Le A c) (h' : Le B c') : Le (A + B) (c + c') := fun v => by rw [ev_add, Complex.add_re, add_mul]; exact add_le_add (h v) (h' v)
lemma Le.op {A : Matrix n n ℂ} {c : ℝ} (h : opN A ≤ c) : Le A c := fun v => (le_abs_self _).trans ((re_ev_le v A).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)))
lemma Le.l1 {A : Matrix n n ℂ} {c : ℝ} (h : Le A c) : Le (FH.HI.l1 A) c := fun v => by
  let w : n → Vec n := fun j => WithLp.toLp 2 fun i => v (i, j)
  have e : ∀ j i, act (A ⊗ₖ (1 : Matrix n n ℂ)) v (i, j) = act A (w j) i := fun j i => by
    rw [act_apply, act_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j] <;> simp (config := {contextual := true}) [kroneckerMap_apply, one_apply, w]
    intro b h1 h2; exact absurd h2.symm h1
  have e1 : ev v (FH.HI.l1 A) = ∑ j, ev (w j) A := by
    unfold ev FH.HI.l1; rw [PiLp.inner_apply, Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by rw [e]; rfl
  rw [e1, Complex.re_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (h (w j)).trans_eq ?_
  rw [EuclideanSpace.norm_sq_eq]; rfl
lemma Le.l2 {A : Matrix n n ℂ} {c : ℝ} (h : Le A c) : Le (FH.HI.l2 A) c := fun v => by
  let w : n → Vec n := fun j => WithLp.toLp 2 fun i => v (j, i)
  have e : ∀ j i, act ((1 : Matrix n n ℂ) ⊗ₖ A) v (j, i) = act A (w j) i := fun j i => by
    rw [act_apply, act_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j] <;> simp (config := {contextual := true}) [kroneckerMap_apply, one_apply, w]
    intro b h1 h2; exact absurd h2.symm h1
  have e1 : ev v (FH.HI.l2 A) = ∑ j, ev (w j) A := by
    unfold ev FH.HI.l2; rw [PiLp.inner_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by rw [e]; rfl
  rw [e1, Complex.re_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (h (w j)).trans_eq ?_
  rw [EuclideanSpace.norm_sq_eq]; rfl
lemma Le.two {A : Matrix n n ℂ} {c : ℝ} (h : Le A c) : Le (FH.HI.two A) (c + c) := h.l1.ad h.l2
end expo

section lay
variable {D : Local} (hD : D.Good)
include hD
/-- the link part as a form -/
lemma QWQ_form {S : Type} [Fintype S] [DecidableEq S] {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn) {W : I → Matrix (S → Loc) (S → Loc) ℂ} {m : ℝ} (hm : 0 ≤ m) (hW : ∀ e, opN (W e) ≤ m) (v : Vec (S → Loc)) :
    |(ev v (∑ e, QWQ D fs sn e (W e))).re| ≤ 4 * m * ∑ x, (ev v (D.qF x)).re := by
  have one : ∀ e, ‖ev v (QWQ D fs sn e (W e))‖ ≤ m * ∑ x ∈ gs2 fs sn e, (ev v (D.qF x)).re := fun e => by
    have q : ev v (QWQ D fs sn e (W e)) = ev (act (D.QX (gs2 fs sn e)) v) (W e) := by
      unfold QWQ ev; rw [inner_act_left, show (D.QX (gs2 fs sn e) : Matrix (S → Loc) (S → Loc) ℂ)ᴴ = D.QX (gs2 fs sn e) from QX_herm D _, ← act_mul, ← act_mul, mul_assoc]
    rw [q]; exact (ev_opN _ _).trans (mul_le_mul (hW e) (QX_le hD _ v) (sq_nonneg _) hm)
  have nq : ∀ x : S, 0 ≤ (ev v (D.qF x)).re := fun x => by rw [Nf_ev hD]; exact sq_nonneg _
  rw [ev_sum]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => one e).trans ?_))
  rw [← Finset.mul_sum, mul_comm 4 m, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hm
  have : ∀ e, ∑ x ∈ gs2 fs sn e, (ev v (D.qF x)).re = ∑ x, if x ∈ gs2 fs sn e then (ev v (D.qF x)).re else 0 := fun e => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG.deg x) (nq x)
set_option maxHeartbeats 4000000 in
/-- **the one-layer generator** (proof of Lemma G.12): its symmetric part is at most `-min H_{μ'} + C(|b|²+g)N` -/
theorem KP_form : ∃ C e1 : ℝ, 0 < C ∧ 0 < e1 ∧ ∀ ε, 0 < ε → ε ≤ e1 → ∀ n : ℕ, Even (n+1) → 4 ≤ n+1 → ∀ (y : FHG.Fld) (μ g β : ℝ), 0 ≤ β → β ≤ 1 → |y.b1| ≤ β → |y.b2| ≤ β → 0 ≤ g → |μ + y.v / D.τ| ≤ 1 →
    Le (FH.P.KP D ε μ (FHG.tor (n+1)) y g) (-gs (-FH.P.KP D ε μ (FHG.tor (n+1)) { v := y.v } 0) + C * (β^2 + g) * ((n+1:ℕ):ℝ)^2) := by
  obtain ⟨C3, ε3, hC3, he3, he3', h3⟩ := H_3_proof hD
  have an := aT_nn D.r; have sn' := aS_nn D
  have kn1 : 0 ≤ k1 D := by unfold k1; positivity
  have kn2 : 0 ≤ k2 D := by unfold k2; positivity
  have hn := opN_nonneg (hl D)
  have ap := aStar_pos hD
  have cR : 0 ≤ cRe D := by unfold cRe; positivity
  set C4 := D.aStar⁻¹ * (4 * (4 * aT D.r)) * C3 with hC4
  have c4 : 0 ≤ C4 := by positivity
  refine ⟨C4 + D.aStar⁻¹ * cRe D + 2, min (min ε3 1) (1 / (2 * (k1 D + k2 D + C4 + 1))), by positivity, by positivity, fun ε e0 hε n hev h4 y μ g β b0 hβ hb1 hb2 hg hμ => ?_⟩
  have e3 : ε ≤ ε3 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e1 : ε ≤ 1 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e2 : ε * (k1 D + k2 D + C4 + 1) ≤ 1/2 := by
    have := hε.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have x1 := mul_nonneg e0.le kn1; have x2 := mul_nonneg e0.le kn2; have x3 := mul_nonneg e0.le c4
  have sq : D.aStar⁻¹ = D.aStar⁻¹ := rfl
  have key : ∀ v : Vec ((FHG.tor (n+1)).V → Loc), ‖v‖ = 1 → (ev v (FH.P.KP D ε μ (FHG.tor (n+1)) y g)).re ≤ -gs (-FH.P.KP D ε μ (FHG.tor (n+1)) { v := y.v } 0) + (C4 + D.aStar⁻¹ * cRe D + 2) * (β^2 + g) * ((n+1:ℕ):ℝ)^2 := by
    set s := FHG.tor (n+1) with hs
    intro v hv
    set N : ℝ := ((n+1:ℕ):ℝ)^2 with hN
    have N0 : 0 < N := by positivity
    have hθ : ∀ e : Bd s, |tiltB s y e| ≤ β := fun e => by unfold tiltB; split_ifs; exacts [hb1, hb2]
    obtain ⟨R, hR, hd⟩ := gH_d2 hD (ord_inj s) (gr_ok (tor_ok hev h4)) b0 hθ hβ e0 e1 (by nlinarith) (by nlinarith)
    have card : (Fintype.card s.V : ℝ) = N := by rw [show Fintype.card s.V = (n+1) * (n+1) by simp [hs, FHG.tor], hN]; push_cast; ring
    rw [card] at hR
    set H0 := FH.P.HP D ε s { v := y.v } with hH0
    have h00 : gH D (ord s) bfs bsn zz ε = H0 := by rw [hH0]; unfold FH.P.HP; congr 1; funext e; unfold tiltB; split_ifs <;> rfl
    -- symmetric part
    have sy : (ev v (FH.P.HP D ε s y)).re = (ev v H0).re + (1/2) * (ev v (dd (gH D (ord s) bfs bsn (tiltB s y) ε) (gH D (ord s) bfs bsn (-tiltB s y) ε) (gH D (ord s) bfs bsn zz ε))).re := by
      have a : (ev v (gH D (ord s) bfs bsn (-tiltB s y) ε)).re = (ev v (FH.P.HP D ε s y)).re := by rw [← gH_star, ev_st]; rfl
      unfold dd; rw [ev_sub', ev_sub', ev_add, Complex.sub_re, Complex.sub_re, Complex.add_re, a, h00]; show _ = _ + 1/2 * ((ev v (FH.P.HP D ε s y)).re + _ - _ - _); ring
    -- failures
    set F := ∑ x, (ev v (D.qF x)).re with hF
    set K := (ev v (-FH.P.KP D ε μ s { v := y.v } 0)).re - gs (-FH.P.KP D ε μ s { v := y.v } 0) with hK
    have hH : (-FH.P.KP D ε μ s { v := y.v } 0) = Hmu D (n+1) ε (μ + y.v / D.τ) := by
      have e : FH.P.HP D ε (FHG.tor (n + 1)) { v := y.v } = Hhat D (n + 1) ε := by rw [← HP_tor D ε n (by omega)]; unfold FH.P.HP; congr 1
      unfold FH.P.KP Hmu; rw [e, Complex.ofReal_zero, zero_smul, add_zero, ← QS_tor, neg_add, neg_neg]; exact (sub_eq_add_neg _ _).symm
    have hF3 : F ≤ C3 * ε^2 * (ε * N + K) := by
      have h := ((h3 ε e0 e3 (n+1) inferInstance hev h4 (μ + y.v / D.τ) hμ).1 (vst v) (vst_state hv)).1
      unfold failD excess at h; rw [← hH, ex_vstv] at h; simp only [ex_vstv] at h
      have Ne : Nn (n+1) = N := rfl
      rw [Ne] at h
      have h' := mul_le_mul_of_nonneg_left h N0.le
      rw [← mul_assoc, mul_inv_cancel₀ N0.ne', one_mul] at h'
      refine h'.trans (le_of_eq ?_)
      show N * (C3 * ε^2 * (ε + K / N)) = _; field_simp
    have K0 : 0 ≤ K := by have := form_ge_gs (-FH.P.KP D ε μ s { v := y.v } 0) v; rw [hv] at this; rw [hK]; linarith
    have wd : ∀ e : Bd s, opN (dd (gW D (ord s) bfs bsn (tiltB s y) e) (gW D (ord s) bfs bsn (-tiltB s y) e) (gW D (ord s) bfs bsn zz e)) ≤ (2*β)^2 * aT D.r := fun e => (gW3 (ord_inj s) hθ hβ e).d2
    have lk := QWQ_form hD (gr_ok (tor_ok hev h4)) (by positivity) wd v
    have rr := re_ev_le v R; rw [hv] at rr
    have db : |(ev v (dd (gH D (ord s) bfs bsn (tiltB s y) ε) (gH D (ord s) bfs bsn (-tiltB s y) ε) (gH D (ord s) bfs bsn zz ε))).re| ≤ (D.aStar * ε)⁻¹ * (4 * ((2*β)^2 * aT D.r) * F) + D.aStar⁻¹ * (cRe D * β^2 * N) := by
      rw [hd, ev_add, ev_smul, ev_smul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < (D.aStar * ε)⁻¹)]; exact mul_le_mul_of_nonneg_left lk (by positivity)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < D.aStar⁻¹)]; exact mul_le_mul_of_nonneg_left (rr.trans (by linarith)) (by positivity)
    have b1 : (D.aStar * ε)⁻¹ * (4 * ((2*β)^2 * aT D.r) * F) ≤ C4 * β^2 * (ε * (ε * N + K)) := by
      calc _ ≤ (D.aStar * ε)⁻¹ * (4 * ((2*β)^2 * aT D.r) * (C3 * ε^2 * (ε * N + K))) := by gcongr
        _ = _ := by rw [hC4]; field_simp; ring
    have b2 : C4 * β^2 * (ε * (ε * N + K)) ≤ C4 * β^2 * N + K := by
      have s1 : β^2 ≤ 1 := by nlinarith
      have s2 : ε * (ε * N) ≤ N := by nlinarith [mul_nonneg e0.le N0.le]
      have s3 : ε * C4 * β^2 ≤ 1 := by nlinarith [mul_nonneg x3 (sq_nonneg β)]
      have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ C4 * β^2)
      nlinarith [mul_le_mul_of_nonneg_right s3 K0]
    have pn : (ev v (∑ x : s.V, (D.bF x + (D.bF x)ᴴ))).re ≤ 2 * N := by
      have := (le_abs_self _).trans (re_ev_le v (pinS D s)); rw [hv] at this
      have q := pinS_opN hD (n+1); unfold pinS at this q; linarith
    have ek : (ev v (FH.P.KP D ε μ s y g)).re = -(ev v (FH.P.HP D ε s y)).re + (μ + y.v / D.τ) * (ev v (QS s.V)).re + g * (ev v (∑ x : s.V, (D.bF x + (D.bF x)ᴴ))).re := by
      unfold FH.P.KP; rw [ev_add, ev_add, ev_smul, ev_smul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [show ev v (-FH.P.HP D ε s y) = -ev v (FH.P.HP D ε s y) by unfold ev; rw [act_neg', inner_neg_right], Complex.neg_re]
    have ek0 : (ev v (-FH.P.KP D ε μ s { v := y.v } 0)).re = (ev v H0).re - (μ + y.v / D.τ) * (ev v (QS s.V)).re := by
      unfold FH.P.KP; rw [Complex.ofReal_zero, zero_smul, add_zero, neg_add, neg_neg, ← sub_eq_add_neg, ev_sub', ev_smul, Complex.sub_re, Complex.re_ofReal_mul]
    have dl := (abs_le.mp db).1
    have gp := mul_le_mul_of_nonneg_left pn hg
    have t1 : 0 ≤ C4 * g * N := by positivity
    have t2 : 0 ≤ D.aStar⁻¹ * cRe D * g * N := by positivity
    have t3 : 0 ≤ D.aStar⁻¹ * cRe D * β^2 * N := by positivity
    have t4 : 0 ≤ C4 * β^2 * N := by positivity
    have t5 : 0 ≤ β^2 * N := by positivity
    have kk : (ev v H0).re - (μ + y.v / D.τ) * (ev v (QS s.V)).re = gs (-FH.P.KP D ε μ s { v := y.v } 0) + K := by rw [← ek0, hK]; ring
    rw [ek, sy, show (C4 + D.aStar⁻¹ * cRe D + 2) * (β^2 + g) * N = C4 * β^2 * N + C4 * g * N + D.aStar⁻¹ * cRe D * β^2 * N + D.aStar⁻¹ * cRe D * g * N + 2 * (β^2 * N) + 2 * (g * N) by ring]
    have b1' := b1.trans b2
    have e5 : D.aStar⁻¹ * (cRe D * β^2 * N) = D.aStar⁻¹ * cRe D * β^2 * N := by ring
    rw [e5] at dl
    linarith
  intro v
  by_cases h0 : v = 0
  · subst h0; unfold ev; simp
  have nv : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have := key (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ nv.ne'])
  have q : (ev (((‖v‖⁻¹ : ℝ) : ℂ) • v) (FH.P.KP D ε μ (FHG.tor (n+1)) y g)).re = (‖v‖^2)⁻¹ * (ev v (FH.P.KP D ε μ (FHG.tor (n+1)) y g)).re := by
    unfold ev; rw [act_vsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; congr 1; rw [← mul_inv, pow_two]
  rw [q, inv_mul_le_iff₀ (by positivity)] at this; linarith
end lay
end FH.HX.U
#print axioms FH.HX.U.opN_E
#print axioms FH.HX.U.KP_form
