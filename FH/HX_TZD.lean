/-
FH.HX_TZD: **Lemma G.3** (pure charge variance, (H24) and (H46)) for `FHG.G_3 mOrd`, `mOrd = 0.02`.
-/
import FH.HX_TZC
import FH.HX_H20
import FH.HX_SE

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section P
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
/-- a projection that commutes with `P` and has `P ≤ c` on its range is below the spectral projection of `P ≤ c` -/
lemma proj_low {H P E : Matrix n n ℂ} (hH : Herm H) (hP : Herm P) (β c : ℝ) (e1 : Eᴴ = E) (e2 : E * E = E) (e3 : E * P = P * E)
    (e4 : ∀ v : Vec n, act E v = v → (ev v P).re ≤ c * ‖v‖^2) :
    (HI.gib β H E).re ≤ (HI.gib β H (HI.fcal P fun x => ((if x ≤ c then 1 else 0 : ℝ) : ℂ))).re := by
  set Θ : Matrix n n ℂ := HI.fcal P fun x => ((if x ≤ c then 1 else 0 : ℝ) : ℂ) with hΘ
  have t1 : Θᴴ = Θ := by rw [hΘ, fcal_star hP]; congr 1; funext x; exact Complex.conj_ofReal _
  have t2 : Θ * Θ = Θ := by rw [hΘ, fcal_mul hP]; congr 1; funext x; split_ifs <;> simp
  have t3 : E * Θ = Θ * E := by rw [hΘ]; exact (fcal_comm hP _ e3.symm).symm
  set S : Matrix n n ℂ := HI.fcal P fun x => ((Real.sqrt (x - c) : ℝ) : ℂ) with hS
  have s1 : Sᴴ = S := by rw [hS, fcal_star hP]; congr 1; funext x; exact Complex.conj_ofReal _
  have s2 : S * S = P * (1 - Θ) - (c:ℂ) • (1 - Θ) := by
    have a : (1 : Matrix n n ℂ) - Θ = HI.fcal P fun x => (1:ℂ) + (-1) * ((if x ≤ c then 1 else 0 : ℝ) : ℂ) := by
      rw [fcal_add hP (fun _ => 1), fcal_smul hP, fcal_one hP, hΘ, neg_one_smul, sub_eq_add_neg]
    have b : P * (1 - Θ) - (c:ℂ) • (1 - Θ) = HI.fcal P fun x => (x:ℂ) * ((1:ℂ) + (-1) * ((if x ≤ c then 1 else 0 : ℝ) : ℂ)) + (-(c:ℂ)) * ((1:ℂ) + (-1) * ((if x ≤ c then 1 else 0 : ℝ) : ℂ)) := by
      rw [fcal_add hP, fcal_smul hP, ← fcal_mul hP, fcal_id hP, ← a, neg_smul, sub_eq_add_neg]
    rw [b, hS, fcal_mul hP]; congr 1; funext x
    by_cases h : x ≤ c
    · rw [if_pos h, Real.sqrt_eq_zero_of_nonpos (by linarith)]; push_cast; ring
    · rw [if_neg h, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have s3 : (HI.fcal P fun x => (((Real.sqrt (x - c))⁻¹ : ℝ) : ℂ)) * S = 1 - Θ := by
    have a : (1 : Matrix n n ℂ) - Θ = HI.fcal P fun x => (1:ℂ) + (-1) * ((if x ≤ c then 1 else 0 : ℝ) : ℂ) := by
      rw [fcal_add hP (fun _ => 1), fcal_smul hP, fcal_one hP, hΘ, neg_one_smul, sub_eq_add_neg]
    rw [a, hS, fcal_mul hP]; congr 1; funext x
    by_cases h : x ≤ c
    · rw [if_pos h, Real.sqrt_eq_zero_of_nonpos (by linarith)]; push_cast; ring
    · have : Real.sqrt (x - c) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [if_neg h, ← Complex.ofReal_mul, inv_mul_cancel₀ this]; push_cast; ring
  have t4 : E - Θ * E = 0 := act_eq_zero fun u => by
    set w := act (E - Θ * E) u with hw
    have w1 : act E w = w := by rw [hw, ← act_mul]; congr 1; rw [mul_sub, ← mul_assoc, t3, mul_assoc, e2]
    have w2 : act (1 - Θ) w = w := by
      rw [hw, ← act_mul]; congr 1; rw [sub_mul, one_mul, mul_sub, ← mul_assoc, t2, sub_self, sub_zero]
    have w3 := e4 w w1
    have w4 : (ev w (S * S)).re = (ev w P).re - c * ‖w‖^2 := by
      have k1 : act (P * (1 - Θ)) w = act P w := by rw [act_mul, w2]
      have k2 : act ((c:ℂ) • (1 - Θ)) w = (c:ℂ) • w := by rw [act_smul, w2]
      have k3 : act (S * S) w = act P w - (c:ℂ) • w := by
        have : S * S = P * (1 - Θ) + (-1:ℂ) • ((c:ℂ) • (1 - Θ)) := by rw [s2, neg_one_smul, sub_eq_add_neg]
        rw [this, act_add, act_smul, k1, k2, neg_one_smul, sub_eq_add_neg]
      unfold ev; rw [k3, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.re_ofReal_mul]; congr 2
      norm_cast
    have w5 := evsq s1 w
    rw [w4] at w5
    have w6 : act S w = 0 := by
      have : ‖act S w‖^2 ≤ 0 := by rw [← w5]; linarith
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
    rw [← w2, ← s3, act_mul, w6]; ext i; simp [act_apply]
  have t5 : Θ * E = E := (sub_eq_zero.mp t4).symm
  have t6 : (Θ - E)ᴴ * (Θ - E) = Θ - E := by
    rw [conjTranspose_sub, t1, e1, sub_mul, mul_sub, mul_sub, t2, t5, t3, t5, e2]; abel
  have := gib_sq hH β (Θ - E)
  rw [t6, sub_eq_add_neg, gib_add, show -E = (-1:ℂ) • E by rw [neg_one_smul], gib_smul, Complex.add_re, neg_one_mul, Complex.neg_re] at this
  linarith
end P

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
/-- **(H46) for the pure model**, complex form -/
lemma h46p {V : ℝ} (hV : 1 ≤ V) (hN : 2 ≤ Nn L) (hβ : 0 < β) (hlo : (ex (rG β (Hm L μ)) (gP L lo)).re ≤ ((Nn L)^4)⁻¹)
    (hv : (Nn L)^2 * sn (rG β (Hm L μ)) (nt (ex (rG β (Hm L μ)) (nq 0)).re 0) ^ 2 ≤ V) :
    ∃ (ψ : Vec (Spin L)) (E y : ℝ), ‖ψ‖ = 1 ∧ act (Hm L μ) ψ = (E:ℂ) • ψ ∧ act (nS L) ψ = (y:ℂ) • ψ ∧ |y - (ex (rG β (Hm L μ)) (nS L)).re| ≤ 10 * V ∧
      E - gs (Hm L μ) ≤ 10 * Nn L / β ∧ mOrd / 8 ≤ (ev ψ (Pop (bS L))).re := by
  have N0 := Nn_pos (L := L)
  have hH := Hm_h (L := L) μ
  have st := rG_state hH β
  have cQ : Hm L μ * nS L = nS L * Hm L μ := (chg0.mp (Hm_chg (L := L) μ)).symm
  have cf : CF ({Hm L μ, nS L} : Set (SOp L)) := by
    constructor
    · rintro A (rfl | rfl) B (rfl | rfl); exacts [rfl, cQ, cQ.symm, rfl]
    · rintro A (rfl | rfl); exacts [Or.inl hH, Or.inr nS_he]
  obtain ⟨k, χ, ho, hχ, hs⟩ := joint_basis cf ⊤ fun A _ v _ => Submodule.mem_top
  have card_log : Real.log (Fintype.card (Spin L)) ≤ Nn L := by
    have e : Fintype.card (Spin L) = 2 ^ (Fintype.card (HI.Site L)) := by rw [Fintype.card_fun, Fintype.card_bool]
    have e' : ((Fintype.card (HI.Site L) : ℕ) : ℝ) = Nn L := by exact_mod_cast card_site (L := L)
    rw [e]; push_cast; rw [Real.log_pow, e']
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    exact mul_le_of_le_one_right N0.le (by linarith)
  have g0 : ∀ X : SOp L, HI.gib β (Hm L μ) X = ex (rG β (Hm L μ)) X := fun X => by rw [gib_rG]
  set ρ := rG β (Hm L μ) with hρ
  set g := gs (Hm L μ) with hg
  set x := (ex ρ (nS L)).re with hx
  set T1 : SOp L := Hm L μ + (-(g:ℂ)) • 1 with hT1
  set D : SOp L := nS L + (-(x:ℂ)) • 1 with hD
  have Dh : Dᴴ = D := by
    rw [hD, conjTranspose_add, conjTranspose_smul, conjTranspose_one, show (nS L)ᴴ = nS L from nS_he, star_neg, Complex.star_def, Complex.conj_ofReal]
  have G1 : (HI.gib β (Hm L μ) T1).re ≤ Nn L / β := by
    rw [hT1, gib_add, gib_smul, gib_one hH, Complex.add_re, mul_one, Complex.neg_re, Complex.ofReal_re]
    have a := gib_exc hH hβ
    have b := div_le_div_of_nonneg_right card_log hβ.le
    linarith
  have G2 : (HI.gib β (Hm L μ) (D * D)).re ≤ V := by
    refine le_trans (le_of_eq ?_) hv
    have e : D = (Nn L : ℂ) • nt (ex ρ (nq 0)).re 0 := by
      have : (Nn L : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
      have xe : (x:ℂ) = (Nn L : ℂ) * ((ex ρ (nq 0)).re : ℂ) := by
        rw [nq0, ex_smul', show ((Nn L)⁻¹ : ℂ) = (((Nn L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, ← hx]; push_cast; field_simp
      unfold nt; rw [if_pos rfl, smul_sub, smul_smul, ← xe, nq0, smul_smul, mul_inv_cancel₀ this, one_smul, hD, neg_smul, sub_eq_add_neg]
    rw [g0]; nth_rewrite 1 [← Dh]; rw [← sn_sq st, e, sn_smul st, mul_pow, Complex.norm_real, Real.norm_of_nonneg N0.le]
  have G4 : (HI.gib β (Hm L μ) (lowP (bq (0 : HI.Site L)))).re ≤ 1/16 := by
    have e : lowP (bq (0 : HI.Site L)) = gP L lo := by
      have : gP L lo = gP L fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then (1:ℝ) else 0 := by
        rw [gP_fn, gP_fn]; refine fnP_ext (opN_b 0) fun t t0 _ => ?_
        beta_reduce
        have : mOrd/4 = 0.005 := by unfold mOrd; norm_num
        unfold lo; rw [this]; by_cases k : t ≤ 0.005
        · rw [if_pos k, if_pos ⟨t0, k⟩]
        · rw [if_neg k, if_neg fun h => k h.2]
      rw [this]; unfold gP lowP; congr 1; funext t; beta_reduce; by_cases k : 0 ≤ t ∧ t ≤ mOrd/4
      · rw [if_pos k, if_pos k, Complex.ofReal_one]
      · rw [if_neg k, if_neg k, Complex.ofReal_zero]
    rw [e, g0]; refine hlo.trans ?_
    rw [inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hN 4)
  obtain ⟨al, hal⟩ : ∃ al, al = β / (10 * Nn L) := ⟨_, rfl⟩
  have alp : 0 < al := by rw [hal]; positivity
  set T : SOp L := (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • (D * D) + ((2:ℝ):ℂ) • lowP (bq (0 : HI.Site L)) with hT
  have GT : (HI.gib β (Hm L μ) T).re < 1 := by
    rw [hT, gib_add, gib_add, gib_smul, gib_smul, gib_smul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have a1 : al * (HI.gib β (Hm L μ) T1).re ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left G1 alp.le).trans (le_of_eq ?_); rw [hal]; field_simp
    have a2 : (10 * V)⁻¹ * (HI.gib β (Hm L μ) (D * D)).re ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left G2 (by positivity)).trans (le_of_eq ?_); field_simp
    linarith
  obtain ⟨i, E, hE, hlt⟩ := pick hH ho (fun v => by rw [← hs]; exact Submodule.mem_top) (fun i => (hχ i).2 _ (Or.inl rfl)) β GT
  have v1 := ho.1 i
  obtain ⟨z, hz⟩ := (hχ i).2 _ (Or.inr rfl)
  set v := χ i
  have zr : ∃ y : ℝ, z = y := by
    have a : ev v (nS L) = z := by unfold ev; rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp
    have b : conj (ev v (nS L)) = ev v (nS L) := by unfold ev; rw [inner_conj_symm, inner_act_left, show (nS L)ᴴ = nS L from nS_he]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp b
    exact ⟨r, by rw [← a, hr]⟩
  obtain ⟨y, rfl⟩ := zr
  have E1 : (ev v T1).re = E - g := by
    rw [hT1]; unfold ev; rw [act_add, act_smul, act_one, hE, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp; ring
  have E2 : (ev v (D * D)).re = (y - x)^2 := by
    have a : act D v = ((y - x : ℝ):ℂ) • v := by rw [hD, act_add, act_smul, act_one, hz, ← add_smul]; push_cast; rfl
    rw [evsq Dh, a, norm_smul, v1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have E4 := low_nn (bq 0 : SOp L) v
  have ge : 0 ≤ E - g := by
    have := gs_le (Hm L μ) v v1; have e : (ev v (Hm L μ)).re = E := by unfold ev; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp
    rw [e] at this; linarith
  have eT : (ev v T).re = al * (E - g) + (10*V)⁻¹ * (y-x)^2 + 2 * (ev v (lowP (bq 0))).re := by
    rw [hT, ← E1, ← E2]; unfold ev
    rw [act_add, act_add, act_smul, act_smul, act_smul, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [eT] at hlt
  have r1 : 0 ≤ al * (E - g) := mul_nonneg alp.le ge
  have r2 : 0 ≤ (10*V)⁻¹ * (y-x)^2 := by positivity
  refine ⟨v, E, y, v1, hE, hz, ?_, ?_, ?_⟩
  · have h2 : (y-x)^2 < 10*V := by
      have : (10*V)⁻¹ * (y-x)^2 < 1 := by linarith
      rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at this
    exact abs_le_of_sq_le_sq (h2.le.trans (by nlinarith)) (by linarith)
  · have h2 : al * (E - g) < 1 := by linarith
    rw [le_div_iff₀ hβ]; rw [hal, div_mul_eq_mul_div, div_lt_one (by positivity)] at h2; linarith
  · exact HX.low_P (opN_b 0) v1 (by linarith)

/-! ## Transport to `FHG.pureL` -/
lemma tN' {L : ℕ} : (FHG.tor L).N = Nn L := by unfold FHG.Shape.N FHG.tor Nn; ring
abbrev tC (L : ℕ) := (FHG.tor L).V → Bool
/-- the permutation matrix of `sE` -/
def Wp (L : ℕ) [NeZero L] : Matrix (Spin L) (tC L) ℂ := (1 : Matrix (tC L) (tC L) ℂ).submatrix (sE L) id
lemma Wp_tw (A : Matrix (tC L) (tC L) ℝ) : Wp L * cx A = ts A * Wp L := by
  ext s t; unfold Wp ts; rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (sE L)]
  simp only [submatrix_apply, id, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single s (fun b _ hb => if_neg fun e => hb ((sE L).injective e).symm) (by simp), if_pos rfl]
  rw [Finset.sum_eq_single ((sE L).symm t) (fun b _ hb => if_neg fun e => hb (by rw [← e, Equiv.symm_apply_apply])) (by simp), if_pos (Equiv.apply_symm_apply _ _), Equiv.apply_symm_apply]
lemma Wp1 : (Wp L)ᴴ * Wp L = 1 := by
  ext a b; unfold Wp; rw [Matrix.mul_apply, ← Equiv.sum_comp (sE L).symm]
  simp only [conjTranspose_apply, submatrix_apply, id, Equiv.apply_symm_apply, one_apply]
  rw [Finset.sum_eq_single a (fun c _ hc => by rw [if_neg hc]; simp) (by simp)]; simp
lemma Wp2 : Wp L * (Wp L)ᴴ = 1 := by
  ext a b; unfold Wp; rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, submatrix_apply, id, one_apply]
  rw [Finset.sum_eq_single (sE L a) (fun c _ hc => by rw [if_neg (Ne.symm hc), zero_mul]) (by simp), if_pos rfl, one_mul]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h ((sE L).injective e).symm]; simp
/-- the generator -/
def Kp (L : ℕ) (μ : ℝ) : Matrix (tC L) (tC L) ℝ := (FHG.pureL (FHG.tor L)).K μ 0 0
lemma Kp_eq (μ : ℝ) : Kp L μ = (FHG.pureL (FHG.tor L)).H - μ • (FHG.pureL (FHG.tor L)).Q := by unfold Kp FHG.Layer.K; rw [zero_smul, zero_smul, sub_zero, sub_zero]
lemma Kp_T (μ : ℝ) : (Kp L μ)ᵀ = Kp L μ := by rw [Kp_eq, transpose_sub, transpose_smul, pureH_symm, pureQ_symm]
lemma ts_sub (A B : Matrix (tC L) (tC L) ℝ) : ts (L := L) (A - B) = ts A - ts B := by unfold ts; rw [cx_sub]; rfl
lemma ts_K (h2 : 2 ≤ L) (μ : ℝ) : ts (Kp L μ) = Hm L μ := by
  rw [Kp_eq, ts_sub]; unfold Hm; exact congrArg₂ _ (ts_H h2) ((ts_smul μ _).trans (by rw [ts_Q]))
lemma gib_ts (h2 : 2 ≤ L) (β μ : ℝ) (X : Matrix (tC L) (tC L) ℝ) : HI.gib β (Hm L μ) (ts X) = (FHG.gib β (Kp L μ) X : ℂ) := by
  rw [← gib_cx (Kp_T μ), ← ts_K h2]
  exact gib_tw Wp1 Wp2 (herm_cx (Kp_T μ)) (by rw [ts_K h2]; exact Hm_h μ) (Wp_tw _) (Wp_tw X) β
lemma gib_ts' (h2 : 2 ≤ L) (β μ : ℝ) (X : Matrix (tC L) (tC L) ℝ) : FHG.gib β (Kp L μ) X = (HI.gib β (Hm L μ) (ts X)).re := by rw [gib_ts h2, Complex.ofReal_re]
def Pp (L : ℕ) : Matrix (tC L) (tC L) ℝ := (FHG.pureL (FHG.tor L)).P
lemma ts_P : ts (Pp L) = Pop (bS L) := by
  have B : ts (L := L) (FHG.pureL (FHG.tor L)).B = bp (bS L) 0 := by
    unfold FHG.Layer.B bp; refine (ts_smul _ _).trans ?_
    rw [tN']; push_cast; congr 1; refine (ts_sum _ _).trans ?_; rw [← Equiv.sum_comp (vE L)]
    exact Finset.sum_congr rfl fun x _ => by rw [chi_symm, chi_zero, map_one, one_smul]; exact ts_lowr x
  unfold Pp FHG.Layer.P Pop; refine (ts_mul _ _).trans ?_; rw [← B]; congr 1; exact ts_T _
lemma Pp_T : (Pp L)ᵀ = Pp L := by unfold Pp FHG.Layer.P; rw [transpose_mul, transpose_transpose]
/-- the vector seen on `tC L` -/
def vt (v : Vec (Spin L)) : Vec (tC L) := WithLp.toLp 2 fun s => v ((sE L).symm s)
lemma vt_norm (v : Vec (Spin L)) : ‖vt v‖ = ‖v‖ := by
  have : ‖vt v‖^2 = ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (sE L)]
    exact Finset.sum_congr rfl fun s _ => by show ‖v ((sE L).symm (sE L s))‖^2 = _; rw [Equiv.symm_apply_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
lemma vt_act (A : Matrix (tC L) (tC L) ℝ) (v : Vec (Spin L)) : act (cx A) (vt v) = vt (act (ts A) v) := by
  ext s; rw [act_apply]; show _ = act (ts A) v ((sE L).symm s); rw [act_apply, ← Equiv.sum_comp (sE L)]
  refine Finset.sum_congr rfl fun t _ => ?_
  show cx A s (sE L t) * v ((sE L).symm (sE L t)) = cx A (sE L ((sE L).symm s)) (sE L t) * v t; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
lemma re_im_eig {A : Matrix (tC L) (tC L) ℝ} {w : Vec (tC L)} {z : ℝ} (h : act (cx A) w = (z:ℂ) • w) : A *ᵥ reV w = z • reV w ∧ A *ᵥ imV w = z • imV w := by
  constructor <;> funext i <;> have h := congrArg (fun x : Vec (tC L) => x i) h <;> simp only [] at h <;> rw [act_apply] at h
  · have := congrArg Complex.re h; rw [Complex.re_sum] at this; simp only [cx_ap, Complex.re_ofReal_mul] at this; exact this.trans (Complex.re_ofReal_mul _ _)
  · have := congrArg Complex.im h; rw [Complex.im_sum] at this; simp only [cx_ap, Complex.im_ofReal_mul] at this; exact this.trans (Complex.im_ofReal_mul _ _)
lemma qf_scale (A : Matrix (tC L) (tC L) ℝ) (a : ℝ) (φ : tC L → ℝ) : FHG.qf A (a • φ) = a * a * FHG.qf A φ := by unfold FHG.qf; rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
lemma dp_nn (φ : tC L → ℝ) : 0 ≤ φ ⬝ᵥ φ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
lemma dp_zero {φ : tC L → ℝ} (p : φ ⬝ᵥ φ = 0) : φ = 0 := funext fun i => mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (φ i)).mp p i (Finset.mem_univ i))
/-- (H24), first clause -/
lemma g3_low {K : ℝ} (h2 : 2 ≤ L) (hh : HI.H24 (bS L) (Hm L μ) β K) (E : Matrix (tC L) (tC L) ℝ) (hE : FHG.Proj (Pp L) E fun x => x ≤ mOrd / 4) : FHG.gib β (Kp L μ) E ≤ ((L : ℝ) ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨p1, p2, p3, p4⟩ := hE
  have hP : Herm (Pop (bS L)) := Pop_h
  have r : ((L : ℝ) ^ 2) ^ (-4 : ℝ) = ((Nn L)^4)⁻¹ := by
    have : (L:ℝ)^2 = Nn L := by unfold Nn; ring
    rw [this, Real.rpow_neg Nn_pos.le]; congr 1; rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [r, gib_ts' h2]
  have c4 : mOrd / 4 = 0.005 := by unfold mOrd; norm_num
  refine le_trans (proj_low (Hm_h μ) hP β (mOrd/4) (by rw [← ts_T, p1]) (by rw [← ts_mul, p2]) (by rw [← ts_P, ← ts_mul, ← ts_mul, p3]) fun v hv => ?_) (le_trans (le_of_eq ?_) (h24_lo hh))
  · have hw : act (cx E) (vt v) = ((1:ℝ):ℂ) • vt v := by rw [vt_act, hv, Complex.ofReal_one, one_smul]
    have parts := re_im_eig hw; rw [one_smul, one_smul] at parts
    have bd : ∀ φ : tC L → ℝ, E *ᵥ φ = φ → FHG.qf (Pp L) φ ≤ mOrd/4 * (φ ⬝ᵥ φ) := fun φ hφ => by
      rcases (dp_nn φ).eq_or_lt with p | p
      · rw [dp_zero p.symm]; simp [FHG.qf]
      · set a := (Real.sqrt (φ ⬝ᵥ φ))⁻¹ with ha
        have a2 : a * a * (φ ⬝ᵥ φ) = 1 := by rw [ha, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
        have := p4 (a • φ) (by rw [mulVec_smul, hφ]) (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, a2])
        rw [qf_scale] at this
        calc FHG.qf (Pp L) φ = (a * a * (φ ⬝ᵥ φ)) * FHG.qf (Pp L) φ := by rw [a2, one_mul]
          _ = a * a * FHG.qf (Pp L) φ * (φ ⬝ᵥ φ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this p.le
    rw [← ts_P, ev_ts]; show (ev (vt v) _).re ≤ _
    rw [ev_cx Pp_T, ← vt_norm, norm_split, mul_add]; exact add_le_add (bd _ parts.1) (bd _ parts.2)
  · rw [gib_rG, c4]; rfl
/-- (H46) -/
lemma g3_46 {C : ℝ} (h2 : 2 ≤ L) (hβ : 0 < β) (hC : 10 ≤ C) {ψ : Vec (Spin L)} {E y : ℝ} (h1 : ‖ψ‖ = 1) (hE : act (Hm L μ) ψ = (E:ℂ) • ψ) (hy : act (nS L) ψ = (y:ℂ) • ψ)
    (a1 : |y - (ex (rG β (Hm L μ)) (nS L)).re| ≤ C) (a2 : E - gs (Hm L μ) ≤ 10 * Nn L / β) (a3 : mOrd / 8 ≤ (ev ψ (Pop (bS L))).re) : FHG.H46 (FHG.pureL (FHG.tor L)) μ β C mOrd false := by
  have N0 := Nn_pos (L := L)
  haveI : Nonempty (tC L) := ⟨fun _ => false⟩
  let w := vt ψ
  have nw : ‖w‖ = 1 := by rw [show ‖w‖ = ‖ψ‖ from vt_norm ψ, h1]
  have vs : ∀ z : ℂ, vt (z • ψ) = z • vt ψ := fun z => rfl
  have eK := re_im_eig (A := Kp L μ) (w := w) (z := E) (by rw [show act (cx (Kp L μ)) w = _ from vt_act _ ψ, ts_K h2, hE, vs])
  have eQ := re_im_eig (A := (FHG.pureL (FHG.tor L)).Q) (w := w) (z := y) (by rw [show act (cx _) w = _ from vt_act _ ψ, ts_Q, hy, vs])
  have mE : gs (Hm L μ) ≤ FHG.minE (Kp L μ) := by
    rw [minE_gs (Kp_T μ)]
    refine le_csInf ⟨_, vt ψ, nw, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    let u : Vec (Spin L) := WithLp.toLp 2 fun s => v (sE L s)
    have e : vt u = v := by ext s; show v (sE L ((sE L).symm s)) = _; rw [Equiv.apply_symm_apply]
    have := gs_le (Hm L μ) u (by rw [← vt_norm, e, hv])
    rw [← ts_K h2, ev_ts, show (WithLp.toLp 2 fun s => u ((sE L).symm s) : Vec (tC L)) = v from e] at this; rwa [ts_K h2] at this
  have ph : mOrd / 8 * (reV w ⬝ᵥ reV w) + mOrd / 8 * (imV w ⬝ᵥ imV w) ≤ FHG.qf (Pp L) (reV w) + FHG.qf (Pp L) (imV w) := by
    have := a3; rw [← ts_P, ev_ts, show (WithLp.toLp 2 fun s => ψ ((sE L).symm s) : Vec (tC L)) = w from rfl, ev_cx Pp_T] at this
    rw [← mul_add, ← norm_split, nw, one_pow, mul_one]; exact this
  have q0 : ∀ φ : tC L → ℝ, φ ⬝ᵥ φ = 0 → FHG.qf (Pp L) φ = 0 := fun φ p => by rw [dp_zero p]; simp [FHG.qf]
  have fin : ∀ φ : tC L → ℝ, 0 < φ ⬝ᵥ φ → mOrd / 8 * (φ ⬝ᵥ φ) ≤ FHG.qf (Pp L) φ → Kp L μ *ᵥ φ = E • φ → (FHG.pureL (FHG.tor L)).Q *ᵥ φ = y • φ → FHG.H46 (FHG.pureL (FHG.tor L)) μ β C mOrd false := fun φ p b1 b2 b3 => by
    set r := (Real.sqrt (φ ⬝ᵥ φ))⁻¹ with hr
    have r2 : r * r * (φ ⬝ᵥ φ) = 1 := by rw [hr, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
    refine ⟨r • φ, E, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (smul_dotProduct r φ (r • φ)).trans (by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, r2])
    · exact (mulVec_smul (Kp L μ) r φ).trans (by rw [b2, smul_comm])
    · exact (mulVec_smul _ r φ).trans ((congrArg (r • ·) b3).trans (smul_comm _ _ _))
    · rw [if_neg Bool.false_ne_true]; trivial
    · have g : FHG.gib β (Kp L μ) (FHG.pureL (FHG.tor L)).Q = (ex (rG β (Hm L μ)) (nS L)).re := by rw [gib_ts' h2, ts_Q, gib_rG]
      show |y - FHG.gib β (Kp L μ) (FHG.pureL (FHG.tor L)).Q| ≤ C; rw [g]; exact a1
    · show E - FHG.minE (Kp L μ) ≤ C * (FHG.tor L).N / β
      rw [tN']; have : 10 * Nn L / β ≤ C * Nn L / β := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC N0.le) hβ.le
      linarith
    · show mOrd / 8 ≤ FHG.qf (Pp L) (r • φ)
      rw [qf_scale]
      calc mOrd / 8 = r * r * (mOrd / 8 * (φ ⬝ᵥ φ)) := by rw [show r * r * (mOrd / 8 * (φ ⬝ᵥ φ)) = mOrd / 8 * (r * r * (φ ⬝ᵥ φ)) by ring, r2, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 (mul_self_nonneg r)
  have ns := norm_split w
  rw [nw, one_pow] at ns
  rcases (dp_nn (reV w)).eq_or_lt with p | p
  · have p' : 0 < imV w ⬝ᵥ imV w := by linarith
    refine fin (imV w) p' ?_ eK.2 eQ.2
    rw [← p, q0 _ p.symm] at ph; linarith
  · rcases le_or_gt (mOrd / 8 * (reV w ⬝ᵥ reV w)) (FHG.qf (Pp L) (reV w)) with b | b
    · exact fin (reV w) p b eK.1 eQ.1
    · have b' : mOrd / 8 * (imV w ⬝ᵥ imV w) < FHG.qf (Pp L) (imV w) := by linarith
      have p' : 0 < imV w ⬝ᵥ imV w := by
        rcases (dp_nn (imV w)).eq_or_lt with p' | p'
        · rw [q0 _ p'.symm, ← p', mul_zero] at b'; exact absurd b' (lt_irrefl _)
        · exact p'
      exact fin (imV w) p' b'.le eK.2 eQ.2
lemma zf_val (k : ZMod L) : ((zf L k : Fin L) : ℕ) = k.val := rfl
lemma cf_rep (k : ZMod L) : FHG.cf L (zf L k) = (rep L k : ℝ) := by
  unfold FHG.cf rep; rw [zf_val]; split_ifs <;> push_cast <;> rfl
/-- the small modes -/
lemma g3_mode (h2 : 2 ≤ L) (q : HI.Site L) : FHG.mode (FHG.pureL (FHG.tor L)) β μ (vE L q) =
    (HI.gib β (Hm L μ) ((bq q)ᴴ * bq q)).re + (HI.gib β (Hm L μ) (bq q * (bq q)ᴴ)).re := by
  have N0 := Nn_pos (L := L)
  have L0 : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  let b : HI.Site L → Matrix (tC L) (tC L) ℝ := fun x => FHG.lowr (FHG.tor L) (vE L x)
  have hb : ∀ x, ts (b x) = bS L x := ts_lowr
  have ch : ∀ x, HI.chi q x = Complex.exp (Complex.I * (pdot q x : ℂ)) := fun x => rfl
  have cc : ∀ x y, (HI.chi q x * conj (HI.chi q y)).re = Real.cos (pdot q x - pdot q y) := fun x y => by
    rw [ch, ch, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, show Complex.I * (pdot q x : ℂ) + -Complex.I * (pdot q y : ℂ) = ((pdot q x - pdot q y : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have an : ∀ x y : HI.Site L, 2 * Real.pi / L * (FHG.cf L (vE L q).1 * (((vE L x).1.1 : ℝ) - (vE L y).1.1) + FHG.cf L (vE L q).2 * (((vE L x).2.1 : ℝ) - (vE L y).2.1)) = pdot q x - pdot q y := fun x y => by
    have a1 : FHG.cf L (vE L q).1 = (rep L q.1 : ℝ) := cf_rep q.1
    have a2 : FHG.cf L (vE L q).2 = (rep L q.2 : ℝ) := cf_rep q.2
    rw [a1, a2]; unfold pdot pj mom co
    show 2 * Real.pi / L * ((rep L q.1 : ℝ) * ((x.1.val : ℝ) - y.1.val) + (rep L q.2 : ℝ) * ((x.2.val : ℝ) - y.2.val)) = _
    simp only [Bool.false_eq_true, if_false, if_true]; ring
  have bb : (bq q)ᴴ * bq q = ((((Nn L)⁻¹)^2 : ℝ) : ℂ) • ∑ x, ∑ y, (HI.chi q x * conj (HI.chi q y)) • ts ((b x)ᵀ * b y) := by
    rw [bqs]; unfold bq bp; rw [smul_mul_smul_comm, Finset.sum_mul]; push_cast; rw [← pow_two]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm, ts_mul, ts_T, hb, hb]
  have bb' : bq q * (bq q)ᴴ = ((((Nn L)⁻¹)^2 : ℝ) : ℂ) • ∑ x, ∑ y, (conj (HI.chi q x) * HI.chi q y) • ts (b x * (b y)ᵀ) := by
    rw [bqs]; unfold bq bp; rw [smul_mul_smul_comm, Finset.sum_mul]; push_cast; rw [← pow_two]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm, ts_mul, ts_T, hb, hb]
  have gs' : ∀ {ι : Type} (s : Finset ι) (F : ι → SOp L), HI.gib β (Hm L μ) (∑ i ∈ s, F i) = ∑ i ∈ s, HI.gib β (Hm L μ) (F i) := fun s F => by rw [gib_rG, ex_sum']; exact Finset.sum_congr rfl fun i _ => by rw [gib_rG]
  have r1 : (HI.gib β (Hm L μ) ((bq q)ᴴ * bq q)).re = ((Nn L)⁻¹)^2 * ∑ x, ∑ y, Real.cos (pdot q x - pdot q y) * FHG.gib β (Kp L μ) ((b x)ᵀ * b y) := by
    rw [bb, gib_smul, Complex.re_ofReal_mul, gs', Complex.re_sum]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_; rw [gs', Complex.re_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [gib_smul, gib_ts h2, Complex.re_mul_ofReal, cc]
  have r2 : (HI.gib β (Hm L μ) (bq q * (bq q)ᴴ)).re = ((Nn L)⁻¹)^2 * ∑ x, ∑ y, Real.cos (pdot q x - pdot q y) * FHG.gib β (Kp L μ) (b x * (b y)ᵀ) := by
    rw [bb', gib_smul, Complex.re_ofReal_mul, gs', Complex.re_sum]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_; rw [gs', Complex.re_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [gib_smul, gib_ts h2, Complex.re_mul_ofReal, mul_comm (conj _), cc, ← Real.cos_neg, neg_sub]
  have L4 : ((L : ℝ) ^ 4)⁻¹ = ((Nn L)⁻¹)^2 := by unfold Nn; rw [inv_pow]; congr 1; ring
  have gA : ∀ X Y : Matrix (tC L) (tC L) ℝ, FHG.gib β (Kp L μ) (X + Y) = FHG.gib β (Kp L μ) X + FHG.gib β (Kp L μ) Y := fun X Y => by unfold FHG.gib; rw [mul_add, trace_add, add_div]
  rw [r1, r2, ← mul_add, ← Finset.sum_add_distrib]; unfold FHG.mode; rw [L4]; congr 1
  rw [← Equiv.sum_comp (vE L)]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Equiv.sum_comp (vE L)]; refine Finset.sum_congr rfl fun y _ => ?_
  rw [an, ← mul_add, ← gA]; rfl
lemma g3_r (q : HI.Site L) : 2 * Real.pi / L * max |FHG.cf L (vE L q).1| |FHG.cf L (vE L q).2| = pinf q := by
  have L0 : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have p0 : 0 < 2 * Real.pi / (L:ℝ) := by have := Real.pi_pos; positivity
  have a1 : FHG.cf L (vE L q).1 = (rep L q.1 : ℝ) := cf_rep q.1
  have a2 : FHG.cf L (vE L q).2 = (rep L q.2 : ℝ) := cf_rep q.2
  have k : ∀ c : ZMod L, 2 * Real.pi / L * |(rep L c : ℝ)| = |mom L c| := fun c => by
    unfold mom; rw [show 2 * Real.pi * (rep L c : ℝ) / L = 2 * Real.pi / L * (rep L c : ℝ) by ring, abs_mul, abs_of_pos p0]
  rw [a1, a2, mul_max_of_nonneg _ _ p0.le, k, k]; rfl
end S
/-- **Lemma G.3** -/
theorem G_3_proof : FHG.G_3 mOrd := by
  obtain ⟨μ1, m1, -, C, hC, L1, H⟩ := H16p
  refine ⟨μ1, m1, max L1 2, 10 * (C + 1), by linarith, fun L ev hL β μ hβ _ hμ => ?_⟩
  have L2 : 2 ≤ L := (le_max_right _ _).trans hL
  haveI : NeZero L := ⟨by omega⟩
  have nL : (L:ℝ)^2 = Nn L := by unfold Nn; ring
  rw [nL] at hβ
  obtain ⟨hh, -, hv⟩ := H L inferInstance ev ((le_max_left _ _).trans hL) β μ hμ hβ
  have N0 := Nn_pos (L := L)
  have β0 : 0 < β := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  have N2 : 2 ≤ Nn L := by have : (2:ℝ) ≤ L := by exact_mod_cast L2
                           unfold Nn; nlinarith
  refine ⟨?_, ⟨fun E hE => g3_low L2 hh E hE, ?_, fun u u0 u1 => ?_⟩, ?_⟩
  · have a1 : FHG.gib β (Kp L μ) ((FHG.pureL (FHG.tor L)).Q * (FHG.pureL (FHG.tor L)).Q) = (ex (rG β (Hm L μ)) (nS L * nS L)).re := by rw [gib_ts' L2, ts_mul, ts_Q, gib_rG]
    have a2 : FHG.gib β (Kp L μ) (FHG.pureL (FHG.tor L)).Q = (ex (rG β (Hm L μ)) (nS L)).re := by rw [gib_ts' L2, ts_Q, gib_rG]
    show FHG.gib β (Kp L μ) _ - FHG.gib β (Kp L μ) _ ^ 2 ≤ _
    rw [a1, a2]
    set ρ := rG β (Hm L μ) with hρ
    set x := (ex ρ (nS L)).re with hx
    have e : nS L + (-(x:ℂ)) • 1 = (Nn L : ℂ) • nt (ex ρ (nq 0)).re 0 := by
      have : (Nn L : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
      have xe : (x:ℂ) = (Nn L : ℂ) * ((ex ρ (nq 0)).re : ℂ) := by
        rw [nq0, ex_smul', show ((Nn L)⁻¹ : ℂ) = (((Nn L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, ← hx]; push_cast; field_simp
      unfold nt; rw [if_pos rfl, smul_sub, smul_smul, ← xe, nq0, smul_smul, mul_inv_cancel₀ this, one_smul, neg_smul, sub_eq_add_neg]
    have Dh : (nS L + (-(x:ℂ)) • 1)ᴴ = nS L + (-(x:ℂ)) • 1 := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, show (nS L)ᴴ = nS L from nS_he, star_neg, Complex.star_def, Complex.conj_ofReal]
    have v : (Nn L)^2 * sn ρ (nt (ex ρ (nq 0)).re 0) ^ 2 = (ex ρ (nS L * nS L)).re - x^2 := by
      have k : (Nn L)^2 * sn ρ (nt (ex ρ (nq 0)).re 0) ^ 2 = sn ρ (nS L + (-(x:ℂ)) • 1) ^ 2 := by rw [e, sn_smul st, mul_pow, Complex.norm_real, Real.norm_of_nonneg N0.le]
      rw [k, sn_sq st, Dh]
      have m : (nS L + (-(x:ℂ)) • 1) * (nS L + (-(x:ℂ)) • 1) = nS L * nS L + ((-(2*x) : ℝ):ℂ) • nS L + ((x^2 : ℝ):ℂ) • 1 := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; push_cast; module
      have o : ex ρ (1 : SOp L) = 1 := by unfold ex; rw [mul_one, st.tr]
      rw [m, ex_add', ex_add', ex_smul', ex_smul', o, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hx, Complex.one_re]; ring
    rw [← v]; linarith
  · show mOrd ≤ FHG.gib β (Kp L μ) (Pp L)
    rw [gib_ts' L2, ts_P]; exact hh.2.1
  · have h := hh.2.2 u u0 u1
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg u0.le _)))
    refine (Equiv.sum_comp (vE L) _).symm.trans (Finset.sum_congr rfl fun q _ => ?_)
    show (if 0 < 2 * Real.pi / L * max |FHG.cf L (vE L q).1| |FHG.cf L (vE L q).2| ∧ 2 * Real.pi / L * max |FHG.cf L (vE L q).1| |FHG.cf L (vE L q).2| ≤ u then _ else 0) = _
    simp only [g3_r]
    by_cases k : 0 < pinf q ∧ pinf q ≤ u
    · rw [if_pos k, if_pos k]; exact g3_mode L2 q
    · rw [if_neg k, if_neg k]
  · obtain ⟨ψ, E, y, b1, b2, b3, b4, b5, b6⟩ := h46p (V := C + 1) (by linarith) N2 β0 (h24_lo hh) (hv.trans (by linarith))
    exact g3_46 L2 β0 (by linarith) b1 b2 b3 b4 b5 b6
end FH.HX.Pm
#print axioms FH.HX.Pm.G_3_proof
#print axioms FH.HX.Pm.proj_low
#print axioms FH.HX.Pm.h46p
