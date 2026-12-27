/-
FH.HX_RB: Lemma A.1, items 1 and 2 for `FH.A.Loc`: simplicity, kernel and gap of `h`, spin singlets, twelve digits of `d_*`.
-/
import FH.HX_RA

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev
open scoped ComplexConjugate

/-! ## Kernel checks -/
namespace OE
def cmm (a b : OE) : OE := ad (ml a b) (sm (-1) (ml b a))
/-- `S⁺` -/
def Spp : OE := ad4 (ml (cr 0) (an 1)) (ml (cr 2) (an 3)) (ml (cr 4) (an 5)) (ml (cr 6) (an 7))
def Nup : OE := ad4 (nn 0) (nn 2) (nn 4) (nn 6)
end OE
/-- all leaves zero -/
def zvt (t : T) : Bool := T.rec true (fun z => decide (z = 0)) (fun _ _ a b => a && b) t
lemma zvt_ev (t : T) (h : zvt t = true) (f) : T.ev t f = 0 := by
  induction t generalizing f with
  | o => rfl
  | l x => exact of_decide_eq_true h
  | n a b ia ib =>
    have h' : (zvt a && zvt b) = true := h
    rw [Bool.and_eq_true] at h'; rw [ev_n]; split_ifs
    · exact ib h'.2 _
    · exact ia h'.1 _
theorem ck1 : zvt ((OE.cmm (OE.hO 0) OE.Spp).run ID) = true := by decide +kernel
theorem ck2 : zvt ((OE.cmm OE.N8 OE.Spp).run ID) = true := by decide +kernel
theorem ck3 : zvt ((OE.ad (OE.cmm OE.Nup OE.Spp) (OE.sm (-1) OE.Spp)).run ID) = true := by decide +kernel
theorem ckDs : 2725820971188035 * (A1.SS*A1.SS) ≤ 10^15 * ip V2 (OE.Dp.run V4) ∧ 10^15 * ip V2 (OE.Dp.run V4) ≤ 2725820971188036 * (A1.SS*A1.SS) := by decide +kernel
lemma den_zero (e : OE) (he : e.ok 8) (h : zvt (e.run ID) = true) : e.den o1 dc1 = 0 := by
  have := mt_run e he ID; rw [mt_ID, mul_one] at this; rw [← this]
  ext s t; show ((T.ev _ _ : ℤ):ℂ) = 0; rw [zvt_ev _ h]; simp
lemma ok_Spp : OE.Spp.ok 8 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ok_Nup : OE.Nup.ok 8 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ok_cmm {a b : OE} (ha : a.ok 8) (hb : b.ok 8) : (OE.cmm a b).ok 8 := ⟨⟨ha, hb⟩, hb, ha⟩
/-- total raising operator -/
def Sup : Matrix U1 U1 ℂ := OE.Spp.den o1 dc1
def nu : Matrix U1 U1 ℂ := diagonal fun s => (nup (s ()) : ℂ)
lemma nup_sum (s : Loc) : (nup s : ℂ) = (if s (md 0) = true then 1 else 0) + (if s (md 2) = true then 1 else 0) + ((if s (md 4) = true then 1 else 0) + (if s (md 6) = true then 1 else 0)) := by
  unfold nup; rw [Finset.card_filter, s4, show md 0 = (0,true) by decide, show md 2 = (1,true) by decide, show md 4 = (2,true) by decide, show md 6 = (3,true) by decide]
  push_cast; ring
lemma den_Nup : OE.Nup.den o1 dc1 = nu := by
  have h : ∀ k, (OE.nn k).den o1 dc1 = diagonal fun s : U1 => if s () (md k) = true then (1:ℂ) else 0 := fun k => num_diag () (md k)
  unfold OE.Nup OE.ad4; rw [OE.den_ad, OE.den_ad, OE.den_ad, h, h, h, h]
  simp only [diagonal_add]; unfold nu; congr 1; funext s; rw [nup_sum]
lemma cmm_eq {a b : OE} (h : (OE.cmm a b).den o1 dc1 = 0) : a.den o1 dc1 * b.den o1 dc1 = b.den o1 dc1 * a.den o1 dc1 := by
  unfold OE.cmm at h; rw [OE.den_ad, OE.den_sm, OE.den_ml, OE.den_ml, Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h; exact h
lemma Sup_h : h0 * Sup = Sup * h0 := by have := cmm_eq (den_zero _ (ok_cmm ok_hO ok_Spp) ck1); rwa [den_hO] at this
lemma Sup_n : nd * Sup = Sup * nd := by have := cmm_eq (den_zero _ (ok_cmm ok_N8 ok_Spp) ck2); rwa [den_N8] at this
lemma Sup_u : nu * Sup = Sup * nu + Sup := by
  have := den_zero (OE.ad (OE.cmm OE.Nup OE.Spp) (OE.sm (-1) OE.Spp)) (And.intro (ok_cmm ok_Nup ok_Spp) ok_Spp) ck3
  unfold OE.cmm at this
  rw [OE.den_ad, OE.den_ad, OE.den_sm, OE.den_sm, OE.den_ml, OE.den_ml, den_Nup, Int.cast_neg, Int.cast_one, neg_one_smul, neg_one_smul] at this
  have e : nu * Sup - (Sup * nu + Sup) = 0 := by rw [← this]; unfold Sup; abel
  exact sub_eq_zero.mp e
/-- an eigenvector of `h` confined to one spin sector is killed by `S⁺` -/
lemma Sup_kill {N a : ℕ} {e E : ℝ} {x v : Vec U1} (A : ∀ w, SN N w → (e + 0.01804) * ‖w‖^2 ≤ (ev w h0).re + ‖(inner ℂ x w : ℂ)‖^2)
    (hx : ∀ s, x s ≠ 0 → nup (s ()) = a) (hv : SN N v) (he : act h0 v = (E:ℂ) • v) (d : |E - e| ≤ 8 * A1.dl) : act Sup v = 0 := by
  have h1 : act h0 (act Sup v) = (E:ℂ) • act Sup v := by rw [← act_mul, Sup_h, act_mul, he, act_vsmul]
  have h2 : act nd (act Sup v) = (N:ℂ) • act Sup v := by
    have : act nd v = (N:ℂ) • v := by
      ext s; unfold nd; rw [act_dg]; show _ = (N:ℂ) * v s
      by_cases h : v s = 0
      · rw [h]; simp
      · rw [hv s h]
    rw [← act_mul, Sup_n, act_mul, this, act_vsmul]
  have h3 : SN N (act Sup v) := fun s hs => by
    have := congrFun (congrArg (fun u : Vec U1 => (u : U1 → ℂ)) h2) s
    have h' : act nd (act Sup v) s = (N:ℂ) * act Sup v s := this
    unfold nd at h'; rw [act_dg] at h'; exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hs h')
  have h4 := sup_near A hx h3 h1 d
  have h5 := sup_near A hx hv he d
  have f : ∀ w : Vec U1, (∀ s, w s ≠ 0 → nup (s ()) = a) → act nu w = (a:ℂ) • w := fun w hw => by
    ext s; unfold nu; rw [act_dg]; show _ = (a:ℂ) * w s
    by_cases h : w s = 0
    · rw [h]; simp
    · rw [hw s h]
  have h6 : act nu (act Sup v) = act Sup (act nu v) + act Sup v := by rw [← act_mul, Sup_u, act_add, act_mul]
  rw [f _ h4, f _ h5, act_vsmul] at h6
  exact (add_eq_left.mp h6.symm)

/-! ## Transport -/
lemma tr_cU (m : LMode) : tr (cOp o1 () m) = FH.A.cc FH.A.lU () m.1 m.2 := tr_c o1 (fun _ _ _ => rfl) () m
lemma tw_inj {a b : Finset (Unit × LMode) → ℂ} (h : tw a = tw b) : a = b := by have := congrArg twi h; rwa [twi_tw, twi_tw] at this
lemma inner_tw (a b : Finset (Unit × LMode) → ℂ) : (inner ℂ (tw a) (tw b) : ℂ) = star a ⬝ᵥ b := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp cfg]
  exact Finset.sum_congr rfl fun T _ => by simp [tw, RCLike.inner_apply, mul_comm]
lemma tr_DU : tr (Dop o1 ()) = FH.A.DD FH.A.lU () := by
  unfold Dop FH.A.DD; rw [tr_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_smul, tr_sub, tr_mul, tr_mul, tr_cU, tr_cU, tr_cU, tr_cU]; rfl
lemma Spp_sum : Sup = ∑ j : ZMod 4, (cOp o1 () (j,true))ᴴ * cOp o1 () (j,false) := by
  unfold Sup OE.Spp OE.ad4
  rw [s4]; simp only [OE.den_ad, OE.den_ml, OE.den_an, OE.den_cr, show dc1 0 = ((),(0,true)) by decide, show dc1 1 = ((),(0,false)) by decide, show dc1 2 = ((),(1,true)) by decide,
    show dc1 3 = ((),(1,false)) by decide, show dc1 4 = ((),(2,true)) by decide, show dc1 5 = ((),(2,false)) by decide, show dc1 6 = ((),(3,true)) by decide, show dc1 7 = ((),(3,false)) by decide]
  rw [← add_assoc]
lemma tr_Sup : tr Sup = FH.A.Splus := by
  rw [Spp_sum, tr_sum]; unfold FH.A.Splus; refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_mul, tr_star, tr_cU, tr_cU]
lemma sum_dg (F : ZMod 4 → U1 → ℂ) : ∑ j, diagonal (F j) = diagonal fun s => ∑ j, F j s := by
  ext s t; rw [Matrix.sum_apply]; by_cases h : s = t
  · subst h; simp only [diagonal_apply_eq]
  · simp only [diagonal_apply_ne _ h, Finset.sum_const_zero]
lemma tr_NN (σ : Bool) : tr (diagonal fun s : U1 => ((Finset.univ.filter fun j : ZMod 4 => s () (j,σ) = true).card : ℂ)) = FH.A.NN FH.A.lU () σ := by
  have : (diagonal fun s : U1 => ((Finset.univ.filter fun j : ZMod 4 => s () (j,σ) = true).card : ℂ)) = ∑ j : ZMod 4, (cOp o1 () (j,σ))ᴴ * cOp o1 () (j,σ) := by
    simp only [num_diag]; rw [sum_dg]; congr 1; funext s; rw [Finset.card_filter]; push_cast; rfl
  rw [this, tr_sum]; unfold FH.A.NN FH.A.nn; refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_mul, tr_star, tr_cU]
lemma tr_nd : tr nd = FH.A.Ntot FH.A.lU () := by
  unfold FH.A.Ntot; rw [← tr_NN, ← tr_NN, ← tr_add, diagonal_add]; unfold nd; congr 2; funext s; rw [nocc_ud]; unfold nup ndn; push_cast; rfl
/-- `h` of (A2) on one plaquette -/
def hU (d : FH.A.Loc) : Matrix U1 U1 ℂ := h0 - (d.E2:ℂ) • 1 - (d.μat : ℂ) • (nd - (2:ℂ) • 1)
lemma tr_hU (d : FH.A.Loc) : tr (hU d) = FH.A.hh FH.A.lU d () := by
  unfold hU FH.A.hh; rw [tr_sub, tr_sub, tr_smul, tr_smul, tr_sub, tr_smul, tr_one, tr_nd, tr_h0]
lemma hU_ev (d : FH.A.Loc) (w : Vec U1) : (ev w (hU d)).re = (ev w h0).re - d.E2 * ‖w‖^2 - d.μat * ((ev w nd).re - 2 * ‖w‖^2) := by
  have o : (inner ℂ w w : ℂ) = ((‖w‖^2 : ℝ):ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  unfold hU ev; rw [act_sub, act_sub, act_smul, act_smul, act_sub, act_smul, act_one, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right, o]
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.ofReal_re]
lemma hU_herm (d : FH.A.Loc) : (hU d)ᴴ = hU d := by
  have a : h0ᴴ = h0 := hRaw_herm o1 ()
  have b : ndᴴ = nd := by unfold nd; rw [diagonal_conjTranspose]; congr 1; funext s; simp
  unfold hU; simp [conjTranspose_sub, conjTranspose_smul, a, b]
lemma hU_eig (d : FH.A.Loc) {N : ℕ} {E : ℝ} {v : Vec U1} (hv : SN N v) (he : act h0 v = (E:ℂ) • v) : act (hU d) v = ((E - d.E2 - d.μat * (N - 2) : ℝ):ℂ) • v := by
  have : act nd v = (N:ℂ) • v := by
    ext s; unfold nd; rw [act_dg]; show _ = (N:ℂ) * v s
    by_cases h : v s = 0
    · rw [h]; simp
    · rw [hv s h]
  unfold hU; rw [act_sub, act_sub, act_smul, act_smul, act_sub, act_smul, act_one, he, this]; push_cast; module

section
variable {d : FH.A.Loc} (h : d.OK)
include h
/-- the facts of `one` in terms of `d` -/
lemma facts : (|d.E2 - e2| ≤ 8 * A1.dl ∧ |d.E4 - e4| ≤ 8 * A1.dl) ∧ (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖tw (d.v false) - (σ:ℂ) • vt V2‖ ≤ 800 * A1.dl) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖tw (d.v true) - (σ:ℂ) • vt V4‖ ≤ 800 * A1.dl) := by
  obtain ⟨τ', σ, ht, H⟩ := one d h
  have O := H 0 0 0 0 0
  refine ⟨⟨O.hE2, O.hE4⟩, ⟨σ, O.sg, O.c2⟩, τ' * σ, ?_, ?_⟩
  · rcases ht with rfl | rfl <;> rcases O.sg with h | h <;> rw [h] <;> norm_num
  · have c4 := O.c4; rw [lift_v4] at c4
    have t2 : (τ':ℂ) * (τ':ℂ) = 1 := by rw [← Complex.ofReal_mul]; rcases ht with rfl | rfl <;> norm_num
    have t1 : ‖(τ':ℂ)‖ = 1 := by rw [Complex.norm_real]; rcases ht with rfl | rfl <;> simp
    have : tw (d.v true) - ((τ' * σ : ℝ):ℂ) • vt V4 = (τ':ℂ) • ((τ':ℂ) • tw (d.v true) - (σ:ℂ) • vt V4) := by
      rw [smul_sub, smul_smul, smul_smul, t2, one_smul]; push_cast; rfl
    rw [this, norm_smul, t1, one_mul]; exact c4
lemma s2e : SN 2 (tw (d.v false)) ∧ act h0 (tw (d.v false)) = (d.E2:ℂ) • tw (d.v false) := (eig_tw 2 d.E2 _).mp h.mem2
lemma s4e : SN 4 (tw (d.v true)) ∧ act h0 (tw (d.v true)) = (d.E4:ℂ) • tw (d.v true) := (eig_tw 4 d.E4 _).mp h.mem4
/-- the ground levels are simple -/
lemma simp_gen {N : ℕ} {a : Bool} {e E : ℝ} {x : Vec U1} (A : ∀ w, SN N w → (e + 0.01804) * ‖w‖^2 ≤ (ev w h0).re + ‖(inner ℂ x w : ℂ)‖^2)
    (hs : SN N (tw (d.v a)) ∧ act h0 (tw (d.v a)) = (E:ℂ) • tw (d.v a)) (hE : |E - e| ≤ 8 * A1.dl) (hc : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖tw (d.v a) - (σ:ℂ) • x‖ ≤ 800 * A1.dl)
    (v) (hv : v ∈ FH.A.eig (FH.A.hraw FH.A.lU ()) (FH.A.nsec N) E) : ∃ c : ℂ, v = c • d.v a := by
  obtain ⟨v1, v2⟩ := (eig_tw N E v).mp hv
  obtain ⟨σ, sg, c⟩ := hc
  set y := tw (d.v a) with hy
  have yn : ‖y‖ = 1 := tw_n d h a
  set k := (inner ℂ y (tw v) : ℂ) with hk
  set w := tw v - k • y with hw
  have w1 : SN N w := (SNs N).sub_mem v1 ((SNs N).smul_mem k hs.1)
  have w2 : act h0 w = (E:ℂ) • w := by rw [hw, sub_eq_add_neg, ← neg_smul, act_vadd, act_vsmul, v2, hs.2]; module
  have w3 : (inner ℂ y w : ℂ) = 0 := by rw [hw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, yn, ← hk]; simp
  have p := A w w1
  have q := ov_small sg c w3
  have r : (ev w h0).re = E * ‖w‖^2 := by unfold ev; rw [w2, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
  rw [r] at p
  have wn := sq_nonneg ‖w‖
  have k2 := mul_le_mul_of_nonneg_right (abs_le.mp hE).2 wn
  have k4 := mul_le_mul_of_nonneg_right dl_le wn
  have w0 : ‖w‖^2 ≤ 0 := by linarith
  have w00 : w = 0 := by rw [← norm_eq_zero]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm w0 wn)
  exact ⟨k, tw_inj (sub_eq_zero.mp w00)⟩
lemma simple2 : ∀ v ∈ FH.A.eig (FH.A.hraw FH.A.lU ()) (FH.A.nsec 2) d.E2, ∃ c : ℂ, v = c • d.v false :=
  simp_gen h pos2 (s2e h) (facts h).1.1 (facts h).2.1
lemma simple4 : ∀ v ∈ FH.A.eig (FH.A.hraw FH.A.lU ()) (FH.A.nsec 4) d.E4, ∃ c : ℂ, v = c • d.v true :=
  simp_gen h pos4 (s4e h) (facts h).1.2 (facts h).2.2
/-- strict gap -/
lemma gapS (w : Vec U1) (o2 : (inner ℂ (tw (d.v false)) w : ℂ) = 0) (o4 : (inner ℂ (tw (d.v true)) w : ℂ) = 0) : 0.01802 * ‖w‖^2 ≤ (ev w (hU d)).re := by
  obtain ⟨⟨E2, E4⟩, ⟨σ, sg, c2⟩, σ', sg', c4⟩ := facts h
  have p := posP w
  have w2 := ov_small sg c2 o2; have w4 := ov_small sg' c4 o4
  have nb := nd_bd w
  rw [hU_ev]
  have wn := sq_nonneg ‖w‖
  have dd := dl_le
  unfold FH.A.Loc.μat
  generalize (ev w nd).re - 2 * ‖w‖^2 = X at *
  generalize ‖w‖^2 = W at *
  have k1 : |((d.E4 - d.E2) / 2 - (e4 - e2) / 2) * X| ≤ 8 * A1.dl * (6 * W) := by
    rw [abs_mul]; refine mul_le_mul ?_ nb (abs_nonneg _) (by have := dl_pos; linarith)
    obtain ⟨x1, x2⟩ := abs_le.mp E2; obtain ⟨y1, y2⟩ := abs_le.mp E4
    rw [abs_le]; constructor <;> linarith
  have k2 : (d.E2 - e2) * W ≤ 8 * A1.dl * W := mul_le_mul_of_nonneg_right (abs_le.mp E2).2 wn
  have k3 := (abs_le.mp k1).2
  have k4 := mul_le_mul_of_nonneg_right dd wn
  linarith
lemma hU0 (a : Bool) : act (hU d) (tw (d.v a)) = 0 := by
  cases a
  · rw [hU_eig d (s2e h).1 (s2e h).2]; norm_num
  · rw [hU_eig d (s4e h).1 (s4e h).2, show d.E4 - d.E2 - d.μat * ((4:ℕ) - 2) = 0 by unfold FH.A.Loc.μat; push_cast; ring]; norm_num
lemma ov24 : (inner ℂ (tw (d.v false)) (tw (d.v true)) : ℂ) = 0 :=
  disj fun s hs => by by_contra h1; have := (s4e h).1 s h1; rw [(s2e h).1 s hs] at this; omega
lemma w_zero {w : Vec U1} (w0 : ‖w‖^2 ≤ 0) : w = 0 := by
  rw [← norm_eq_zero]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm w0 (sq_nonneg _))
/-- the kernel of `h` -/
lemma kernel (v) : FH.A.hh FH.A.lU d () *ᵥ v = 0 ↔ ∃ c c' : ℂ, v = c • d.v false + c' • d.v true := by
  constructor
  · intro hv
    have hv' : act (hU d) (tw v) = 0 := by rw [act_tw, tr_hU, hv]; rfl
    set x := tw (d.v false) with hx
    set y := tw (d.v true) with hy
    have o : (inner ℂ x y : ℂ) = 0 := ov24 h
    have o' : (inner ℂ y x : ℂ) = 0 := by rw [← inner_conj_symm, o, map_zero]
    have xn : (inner ℂ x x : ℂ) = 1 := by rw [inner_self_eq_norm_sq_to_K, tw_n d h]; simp
    have yn : (inner ℂ y y : ℂ) = 1 := by rw [inner_self_eq_norm_sq_to_K, tw_n d h]; simp
    set w := tw v + ((-(inner ℂ x (tw v) : ℂ)) • x + (-(inner ℂ y (tw v) : ℂ)) • y) with hw
    have w1 : act (hU d) w = 0 := by rw [hw, act_vadd, act_vadd, act_vsmul, act_vsmul, hv', hU0 h, hU0 h]; simp
    have w2 : (inner ℂ x w : ℂ) = 0 := by rw [hw, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, o, xn]; ring
    have w3 : (inner ℂ y w : ℂ) = 0 := by rw [hw, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, o', yn]; ring
    have g := gapS h w w2 w3
    have g0 : (ev w (hU d)).re = 0 := by unfold ev; rw [w1]; simp
    have w0 := w_zero h (w := w) (by linarith)
    refine ⟨(inner ℂ x (tw v) : ℂ), (inner ℂ y (tw v) : ℂ), tw_inj ?_⟩
    have e : tw v = (inner ℂ x (tw v) : ℂ) • x + (inner ℂ y (tw v) : ℂ) • y := by
      have := w0; rw [hw] at this
      rw [neg_smul, neg_smul, ← neg_add, ← sub_eq_add_neg, sub_eq_zero] at this; exact this
    exact e
  · rintro ⟨c, c', rfl⟩
    have z : ∀ a, FH.A.hh FH.A.lU d () *ᵥ d.v a = 0 := fun a => tw_inj (by rw [← tr_hU, ← act_tw, hU0 h]; rfl)
    rw [mulVec_add, mulVec_smul, mulVec_smul, z, z]; simp
/-- all other eigenvalues exceed `0.0180` -/
lemma eig_gap (E : ℝ) (v) (v0 : v ≠ 0) (hv : FH.A.hh FH.A.lU d () *ᵥ v = (E:ℂ) • v) : E = 0 ∨ 0.0180 < E := by
  by_cases hE : E = 0
  · exact Or.inl hE
  · right
    have hv' : act (hU d) (tw v) = (E:ℂ) • tw v := by rw [act_tw, tr_hU, hv]; rfl
    have ort : ∀ a, (inner ℂ (tw (d.v a)) (tw v) : ℂ) = 0 := fun a => by
      have e1 : (inner ℂ (act (hU d) (tw (d.v a))) (tw v) : ℂ) = inner ℂ (tw (d.v a)) (act (hU d) (tw v)) := by rw [inner_act_left, hU_herm]
      rw [hU0 h, inner_zero_left, hv', inner_smul_right] at e1
      exact (mul_eq_zero.mp e1.symm).resolve_left (by exact_mod_cast hE)
    have g := gapS h _ (ort false) (ort true)
    have r : (ev (tw v) (hU d)).re = E * ‖tw v‖^2 := by unfold ev; rw [hv', inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
    rw [r] at g
    have nz : tw v ≠ 0 := fun h0 => v0 (tw_inj h0)
    have := le_of_mul_le_mul_right g (by positivity)
    linarith
/-- the ground vectors are singlets -/
lemma singlet (a : Bool) : FH.A.Splus *ᵥ d.v a = 0 ∧ (FH.A.NN FH.A.lU () true - FH.A.NN FH.A.lU () false) *ᵥ d.v a = 0 := by
  have z : act Sup (tw (d.v a)) = 0 := by
    cases a
    · exact Sup_kill pos2 (fun t ht => (vt_sup ckV2 t ht).1) (s2e h).1 (s2e h).2 (facts h).1.1
    · exact Sup_kill pos4 (fun t ht => (vt_sup ckV4 t ht).1) (s4e h).1 (s4e h).2 (facts h).1.2
  refine ⟨tw_inj (by rw [← tr_Sup, ← act_tw, z]; rfl), tw_inj ?_⟩
  have u : ∀ s, tw (d.v a) s ≠ 0 → nup (s ()) = ndn (s ()) := fun s hs => by
    cases a
    · have h1 := sup_near pos2 (fun t ht => (vt_sup ckV2 t ht).1) (s2e h).1 (s2e h).2 (facts h).1.1 s hs
      have h2 := (s2e h).1 s hs; rw [nocc_ud] at h2; omega
    · have h1 := sup_near pos4 (fun t ht => (vt_sup ckV4 t ht).1) (s4e h).1 (s4e h).2 (facts h).1.2 s hs
      have h2 := (s4e h).1 s hs; rw [nocc_ud] at h2; omega
  rw [← tr_NN, ← tr_NN, ← tr_sub, ← act_tw]
  ext s; rw [act_sub]; show act _ _ s - act _ _ s = 0; rw [act_dg, act_dg]
  by_cases hs : tw (d.v a) s = 0
  · rw [hs]; simp
  · have : (Finset.univ.filter fun j : ZMod 4 => s () (j,true) = true).card = (Finset.univ.filter fun j : ZMod 4 => s () (j,false) = true).card := u s hs
    rw [this, sub_self]
/-- `d_*` -/
lemma dstar_num : ∃ ds : ℝ, (ds : ℂ) = star (d.v false) ⬝ᵥ (FH.A.DD FH.A.lU () *ᵥ d.v true) ∧ 2.71 < |ds| ∧ |(|ds| - 2.725820971188)| < 1e-12 := by
  obtain ⟨τ', σ, ht, H⟩ := one d h
  have O := H 0 0 0 0 0
  obtain ⟨-, ⟨σ2, sg2, c2⟩, σ4, sg4, c4⟩ := facts h
  set x := tw (d.v false) with hx
  set y := tw (d.v true) with hy
  have im := (RV_tw d false).im (RV.act Dop_RM (RV_tw d true))
  set ds := (inner ℂ x (act (Dop o1 ()) y) : ℂ).re with hds
  have e : (inner ℂ x (act (Dop o1 ()) y) : ℂ) = (ds:ℂ) := Complex.ext rfl (by simpa using im)
  refine ⟨ds, by rw [← e, act_tw, tr_DU, inner_tw], ?_⟩
  have xn : ‖x‖ = 1 := tw_n d h false
  have yn : ‖y‖ = 1 := tw_n d h true
  have k : (inner ℂ x (act (Dop o1 ()) y) : ℂ) = ((σ2 * σ4 : ℝ):ℂ) * inner ℂ (vt V2) (act (Dop o1 ()) (vt V4)) + (inner ℂ (x - (σ2:ℂ) • vt V2) (act (Dop o1 ()) y) +
      inner ℂ ((σ2:ℂ) • vt V2) (act (Dop o1 ()) (y - (σ4:ℂ) • vt V4))) := by
    have a : act (Dop o1 ()) (y - (σ4:ℂ) • vt V4) = act (Dop o1 ()) y - (σ4:ℂ) • act (Dop o1 ()) (vt V4) := by rw [sub_eq_add_neg, ← neg_smul, act_vadd, act_vsmul, neg_smul, ← sub_eq_add_neg]
    rw [a, inner_sub_left, inner_sub_right, inner_smul_left (vt V2) ((σ4:ℂ) • act (Dop o1 ()) (vt V4)), inner_smul_right, Complex.conj_ofReal]; push_cast; ring
  have e1 : (inner ℂ (vt V2) (act (Dop o1 ()) (vt V4)) : ℂ) = ((Sr⁻¹^2 * (ip V2 (OE.Dp.run V4) : ℤ) : ℝ):ℂ) := by
    rw [← den_Dp, act_vt _ ok_Dp]; unfold vt; rw [inner_smul_left, inner_smul_right, inner1 _ _ wfV2 ckD.2, Complex.conj_ofReal]; push_cast; ring
  set q := Sr⁻¹^2 * ((ip V2 (OE.Dp.run V4) : ℤ):ℝ) with hq
  have q1 : 2.725820971188035 ≤ q ∧ q ≤ 2.725820971188036 := by
    have h1 : ((2725820971188035 * (A1.SS*A1.SS) : ℤ):ℝ) ≤ ((10^15 * ip V2 (OE.Dp.run V4) : ℤ):ℝ) := by exact_mod_cast ckDs.1
    have h2 : ((10^15 * ip V2 (OE.Dp.run V4) : ℤ):ℝ) ≤ ((2725820971188036 * (A1.SS*A1.SS) : ℤ):ℝ) := by exact_mod_cast ckDs.2
    push_cast [SS_r] at h1 h2
    have S0 := Sr_pos
    rw [hq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; constructor <;> linarith
  have n1 : ‖act (Dop o1 ()) y‖ ≤ 8 := (act_le _ _).trans (by rw [yn, mul_one]; exact Dop_8)
  have n2' : ‖act (Dop o1 ()) (y - (σ4:ℂ) • vt V4)‖ ≤ 8 * (800 * A1.dl) := (act_le _ _).trans (mul_le_mul Dop_8 c4 (norm_nonneg _) (by norm_num))
  have n3 : ‖(σ2:ℂ) • vt V2‖ ≤ 1.1 := by rw [norm_smul, Complex.norm_real, show ‖σ2‖ = 1 by rcases sg2 with rfl | rfl <;> simp, one_mul]; exact vt_le (vt_n wfV2 ckN2)
  have b1 := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (x - (σ2:ℂ) • vt V2) (act (Dop o1 ()) y)).trans (mul_le_mul c2 n1 (norm_nonneg _) (by have := dl_pos; positivity)))
  have b2 := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) ((σ2:ℂ) • vt V2) (act (Dop o1 ()) (y - (σ4:ℂ) • vt V4))).trans (mul_le_mul n3 n2' (norm_nonneg _) (by norm_num)))
  have dd := dl_le
  have fin : |ds - (σ2 * σ4) * q| ≤ 1e-15 := by
    rw [hds, k, e1, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, add_sub_cancel_left]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_); linarith
  obtain ⟨f1, f2⟩ := abs_le.mp fin
  have sg : σ2 * σ4 = 1 ∨ σ2 * σ4 = -1 := by rcases sg2 with rfl | rfl <;> rcases sg4 with rfl | rfl <;> norm_num
  obtain ⟨q2, q3⟩ := q1
  have ab : |(|ds| - q)| ≤ 1e-15 := by
    rcases sg with s | s <;> rw [s] at f1 f2
    · rw [abs_of_pos (show 0 < ds by linarith), abs_le]; constructor <;> linarith
    · rw [abs_of_neg (show ds < 0 by linarith), abs_le]; constructor <;> linarith
  obtain ⟨g1, g2⟩ := abs_le.mp ab
  refine ⟨by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith
end
end FH.HX
#print axioms FH.HX.kernel
#print axioms FH.HX.eig_gap
#print axioms FH.HX.singlet
#print axioms FH.HX.dstar_num
#print axioms FH.HX.simple4
