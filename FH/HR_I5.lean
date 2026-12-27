/-
FH.HR_I5 (second encoding of Parts H, I): `Wedge` of FH.I_Modes proved; Lemma I.5 from `I_1'` and `I_3`.
* `shell_one`: one momentum vector, one shell.   * `wedge_proof`: `Wedge` with an explicit constant that does not see `ε`, `L`, `μ`.
* `I_5_proof`: Lemma I.5.   * `I_16_of'`: Theorem I.16 without the assumptions `h5`, `hcov` of `I_16_of`.
-/
import FH.HR_Wedge

open Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

lemma sin_lb {x u : ℝ} (hu : 0 < u) (h1 : u/2 < |x|) (h2 : |x| ≤ 1/2) : u/4 ≤ |Real.sin x| := by
  have key : ∀ y : ℝ, 0 < y → y ≤ 1/2 → y/2 ≤ Real.sin y := by
    intro y h0 h1
    have h2 := (abs_le.mp (Real.sin_bound (x := y) (by rw [abs_of_pos h0]; linarith))).1
    rw [abs_of_pos h0] at h2
    have a1 : y^2 ≤ 1/4 := by nlinarith
    have a2 : y^3 ≤ 1/4 * y := by nlinarith
    have a3 : y^4 ≤ 1/4 * y := by nlinarith [mul_pos h0 h0]
    linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at h1 h2
    have := key x (by linarith) h2
    exact (by linarith : u/4 ≤ Real.sin x).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at h1 h2
    have := key (-x) (by linarith) h2
    rw [Real.sin_neg] at this
    exact (by linarith : u/4 ≤ -Real.sin x).trans (neg_le_abs _)

lemma wy_pt {A B y z Cb Ce e m K : ℝ} (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce) (hKe : 8 * Ce ≤ K) (hKb : 3 * Cb ≤ K) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (r1 : y / 2 ≤ z) (r2 : z ≤ 3/2 * y) (a : 0 ≤ A) (b : 0 ≤ B) (he : 0 ≤ e) (e1 : e ≤ Ce * m) (c : A + B ≤ Cb * m + e * (z + y)) :
    2 * (A * y + z * B) ≤ K * m * y + K * m * y^2 := by
  have h1 : z * B ≤ 3/2 * y * B := mul_le_mul_of_nonneg_right r2 b
  have h2 : A * y ≤ 3/2 * y * A := by nlinarith [mul_nonneg a hy]
  have h3 : A + B ≤ Cb * m + Ce * m * (5/2 * y) := by
    have e3 : e * (z + y) ≤ Ce * m * (5/2 * y) := mul_le_mul e1 (by linarith) (by linarith) (by positivity)
    linarith
  have h4 : 3 * y * (A + B) ≤ 3 * y * (Cb * m + Ce * m * (5/2 * y)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 3 * Cb * (m * y) ≤ K * (m * y) := mul_le_mul_of_nonneg_right hKb (by positivity)
  have h6 : 8 * Ce * (m * y^2) ≤ K * (m * y^2) := mul_le_mul_of_nonneg_right hKe (by positivity)
  have h7 : 0 ≤ Ce * (m * y^2) := by positivity
  nlinarith

section One
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma ex_vst' (χ : Vec (Fock L)) (A : FOp L) : (ex (vst χ) (Aᴴ * A)).re = ‖act A χ‖^2 := by
  have h : ex (vst χ) (Aᴴ * A) = ((‖act A χ‖^2 : ℝ):ℂ) := by
    have h1 : ex (vst χ) (Aᴴ * A) = inner ℂ χ (act (Aᴴ * A) χ) := by
      unfold ex; rw [trace_mul_comm, PiLp.inner_apply, trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, mul_apply, act_apply, RCLike.inner_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by unfold vst; ring
    rw [h1, act_mul, ← inner_act_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h, Complex.ofReal_re]
set_option maxHeartbeats 2000000 in
/-- one wedge -/
theorem wedge_one {ε μ Cb Ce C4 K : ℝ} (hK : 1 ≤ K) (hKe : 8 * Ce ≤ K) (hKb : 3 * Cb ≤ K) (hK4 : C4 ≤ K) (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb)
    {χ : Vec (Fock L)} (hs : χ ∈ GG D L ε μ) (hm : IsMom L χ)
    (he0 : 0 ≤ secMin L (Hmu D L ε μ) - gs (Hmu D L ε μ)) (he1 : secMin L (Hmu D L ε μ) - gs (Hmu D L ε μ) ≤ Ce / Nn L)
    (hB : ∀ p, ‖Lf χ (bp D.bF p) (Hmu D L ε μ - (gs (Hmu D L ε μ):ℂ) • 1)‖ ≤ Cb / Nn L) (h5 : I5at D C4 ε μ L)
    (j : Bool) {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1/2) (W : Finset (Site L))
    (hW : ∀ p ∈ W, (u/2 < pinf p ∧ pinf p ≤ u) ∧ u/2 < |pj p j| ∧ 4 / Nn L ≤ ‖act (bp D.bF p) χ‖^2) :
    ∑ p ∈ W, ‖act (bp D.bF p) χ‖^2 ≤ 3 * K * u^((2:ℝ)/3) + 10 * K * (Nn L)^(-(1/4):ℝ) := by
  have hNp := Nn_pos (L := L)
  have hN1 : 1 ≤ Nn L := by
    unfold Nn; have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    nlinarith
  set H := Hmu D L ε μ with hH
  set K0 : FOp L := H - (gs H:ℂ) • 1 with hK0
  set e : ℝ := secMin L H - gs H with he
  have hKh : Herm K0 := (Hmu_herm D L ε μ).sub (herm_one.rsmul _)
  have hχe : act K0 χ = (e:ℂ) • χ := by
    rw [hK0, act_sub, act_smul, act_one, hs.2, ← sub_smul, he]; push_cast; rfl
  have hKQ : K0 * Qop L = Qop L * K0 := by
    have := (Hmu_cons hD L ε μ).commQ L
    rw [hK0, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hKT : ∀ a, TT a * K0 = K0 * TT a := by
    intro a; refine (cj_comm (TT_im a).u2 ?_).1
    rw [hK0, cj_sub, cj_smul, cj_one (TT_im a).u1, cov_Hmu hD (shift_aut a) (TT_im a)]
  have O := orth_of hD hKQ hKT hs.1 hm
  set up : Site L → Vec (Fock L) := fun p => act (bp D.bF p)ᴴ χ with hup
  set vp : Site L → Vec (Fock L) := fun p => act (bp D.bF p) χ with hvp
  have pos : ∀ w : Vec (Fock L), 0 ≤ (ev w K0).re := by
    intro w
    have h1 := form_ge_gs H w
    have h2 : (ev w K0).re = (ev w H).re - gs H * ‖w‖^2 := by
      have : ev w K0 = ev w H - ((gs H * ‖w‖^2 : ℝ):ℂ) := by
        unfold ev; rw [hK0, act_sub, act_smul, act_one, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [this, Complex.sub_re, Complex.ofReal_re]
    linarith
  have diff : ∀ p, |‖up p‖^2 - ‖vp p‖^2| ≤ 2 / Nn L := by
    intro p
    have h1 := bb_small hD hm.1 p
    have h2 : ev χ (brk (bp D.bF p) (bp D.bF p)ᴴ) = ((‖up p‖^2 - ‖vp p‖^2 : ℝ):ℂ) := by
      unfold ev brk; rw [act_sub, inner_sub_right, act_mul, act_mul, ← inner_act, inner_act, ← inner_act_left]
      rw [show (inner ℂ χ (act (bp D.bF p) (act (bp D.bF p)ᴴ χ)) : ℂ) = inner ℂ (up p) (up p) by rw [← inner_act]]
      rw [show act (bp D.bF p) χ = vp p from rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rwa [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  have sum7 : ∀ p, (ev (up p) K0).re + (ev (vp p) K0).re ≤ Cb / Nn L + e * (‖up p‖^2 + ‖vp p‖^2) := by
    intro p
    have h1 := congrArg Complex.re (I7_identity K0 (bp D.bF p) hKh χ e hχe)
    have h2 := (Complex.re_le_norm _).trans (hB p)
    rw [Complex.add_re, Complex.add_re] at h1
    have h3 : ((e:ℂ) * ((‖act (bp D.bF p)ᴴ χ‖^2 + ‖act (bp D.bF p) χ‖^2 : ℝ):ℂ)).re = e * (‖up p‖^2 + ‖vp p‖^2) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h3] at h1
    unfold Lf at h2
    linarith
  -- signs
  let σ : Site L → ℝ := fun p => if 0 ≤ Real.sin (pj p j) then -1 else 1
  have hσ : ∀ p, σ p ^ 2 = 1 := by intro p; show (if _ then (-1:ℝ) else 1)^2 = 1; split_ifs <;> norm_num
  have hσs : ∀ p, σ p * (-(2 * Nn L) * Real.sin (pj p j)) = 2 * Nn L * |Real.sin (pj p j)| := by
    intro p; show (if _ then (-1:ℝ) else 1) * _ = _
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  -- `n = N^{-1/2}`
  set n : ℝ := (Nn L)^(-(1/2):ℝ) with hn
  have hn0 : 0 < n := Real.rpow_pos_of_pos hNp _
  have hn2 : n^2 = (Nn L)⁻¹ := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le, show (-(1/2):ℝ) * ((2:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hn1 : n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hhN : Nn L * (hN L)^2 = n := hN_sq hNp
  have hh : (hN L)^2 = n^3 := by
    have : (hN L)^2 = n * (Nn L)⁻¹ := by rw [← hhN]; field_simp
    rw [this, ← hn2]; ring
  have hnh : n^((1:ℝ)/2) = (Nn L)^(-(1/4):ℝ) := by rw [hn, ← Real.rpow_mul hNp.le]; norm_num
  -- the sums
  set I : ℝ := ∑ p ∈ W, ‖vp p‖^2 with hI
  set S : ℝ := ∑ p ∈ W, (‖vp p‖^2)^2 with hS
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => sq_nonneg _
  have ratio : ∀ p ∈ W, ‖vp p‖^2 / 2 ≤ ‖up p‖^2 ∧ ‖up p‖^2 ≤ 3/2 * ‖vp p‖^2 := by
    intro p hp
    have h1 := abs_le.mp (diff p); have h2 := (hW p hp).2.2
    have h3 : 4 / Nn L = 2 * (2 / Nn L) := by ring
    rw [h3] at h2
    constructor <;> [linarith [h1.1, show 2 * (2 / Nn L) ≤ ‖vp p‖^2 from h2]; linarith [h1.2, show 2 * (2 / Nn L) ≤ ‖vp p‖^2 from h2]]
  have quad := fun x => quad_of hKh hm.1 hχe hup hvp O j (hN L) (K * n) W σ hσ (fun w => by
    have := h5 j w
    rw [mul_assoc C4, hhN] at this
    have h2 : C4 * n * ‖w‖^2 ≤ K * n * ‖w‖^2 := by gcongr
    linarith) x
  set R : ℝ := ∑ p ∈ W, σ p * (-(2 * Nn L) * Real.sin (pj p j)) * (2 * (‖up p‖^2 * ‖vp p‖^2)) with hR
  set Wy : ℝ := ∑ p ∈ W, 2 * ((ev (up p) K0).re * ‖vp p‖^2 + ‖up p‖^2 * (ev (vp p) K0).re) with hWy
  set Wn : ℝ := ∑ p ∈ W, 2 * (‖up p‖^2 * ‖vp p‖^2) with hWn
  have bR : (n^2)⁻¹ * u * S / 2 ≤ R := by
    rw [hn2, inv_inv, hS, hR, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    have h1 : pinf p ≤ 1/2 := (hW p hp).1.2.trans hu2
    have h2 : |pj p j| ≤ 1/2 := le_trans (by unfold pinf; cases j; exacts [le_max_left _ _, le_max_right _ _]) h1
    have h3 := sin_lb hu (hW p hp).2.1 h2
    have h4 := (ratio p hp).1
    rw [hσs]
    have h5 : ‖vp p‖^2 / 2 * ‖vp p‖^2 ≤ ‖up p‖^2 * ‖vp p‖^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have h6 : 0 ≤ ‖vp p‖^2 / 2 * ‖vp p‖^2 := by positivity
    calc Nn L * u * (‖vp p‖^2)^2 / 2 = 2 * Nn L * (u/4) * (2 * (‖vp p‖^2 / 2 * ‖vp p‖^2)) := by ring
      _ ≤ 2 * Nn L * |Real.sin (pj p j)| * (2 * (‖up p‖^2 * ‖vp p‖^2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (by linarith) (by positivity) (by positivity)
  have bWn : 0 ≤ Wn ∧ Wn ≤ 3 * S := by
    refine ⟨Finset.sum_nonneg fun p _ => by positivity, ?_⟩
    rw [hWn, hS, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
    have := mul_le_mul_of_nonneg_right (ratio p hp).2 (sq_nonneg ‖vp p‖); nlinarith
  have bWy : 0 ≤ Wy ∧ Wy ≤ K * I * n^2 + K * n^2 * S := by
    refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg zero_le_two (add_nonneg (mul_nonneg (pos (up p)) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (pos (vp p)))), ?_⟩
    have : ∀ p ∈ W, 2 * ((ev (up p) K0).re * ‖vp p‖^2 + ‖up p‖^2 * (ev (vp p) K0).re) ≤ K * n^2 * ‖vp p‖^2 + K * n^2 * (‖vp p‖^2)^2 := by
      intro p hp
      have c := sum7 p
      rw [div_eq_mul_inv, ← hn2] at c
      refine wy_pt hCb hCe hKe hKb (sq_nonneg n) (sq_nonneg _) (ratio p hp).1 (ratio p hp).2 (pos (up p)) (pos (vp p)) he0 ?_ c
      rw [hn2]; exact he1
    calc Wy ≤ ∑ p ∈ W, (K * n^2 * ‖vp p‖^2 + K * n^2 * (‖vp p‖^2)^2) := Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have bCS : I^2 * n^2 ≤ u^2 * S := by
    have h1 : I^2 ≤ W.card * S := by
      have := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) (fun p => ‖vp p‖^2)
      simpa using this
    have h2 := shell_card hu W fun p hp => (hW p hp).1
    have h3 : I^2 ≤ u^2 * Nn L * S := h1.trans (mul_le_mul_of_nonneg_right h2 hS0)
    rw [hn2]
    calc I^2 * (Nn L)⁻¹ ≤ u^2 * Nn L * S * (Nn L)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by field_simp
  have fin := wedge_bound hK hn0 hn1 hu hh ⟨he0, ?_⟩ hI0 hS0 quad bR bWn bWy bCS
  · rw [hnh] at fin; exact fin
  · refine he1.trans ?_
    rw [hn2, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- one shell, one momentum vector -/
theorem shell_one {ε μ Cb Ce C4 K : ℝ} (hK : 1 ≤ K) (hKe : 8 * Ce ≤ K) (hKb : 3 * Cb ≤ K) (hK4 : C4 ≤ K) (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb)
    {χ : Vec (Fock L)} (hs : χ ∈ GG D L ε μ) (hm : IsMom L χ)
    (he0 : 0 ≤ secMin L (Hmu D L ε μ) - gs (Hmu D L ε μ)) (he1 : secMin L (Hmu D L ε μ) - gs (Hmu D L ε μ) ≤ Ce / Nn L)
    (hB : ∀ p, ‖Lf χ (bp D.bF p) (Hmu D L ε μ - (gs (Hmu D L ε μ):ℂ) • 1)‖ ≤ Cb / Nn L) (h5 : I5at D C4 ε μ L)
    {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1/2) :
    ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then ‖act (bp D.bF p) χ‖^2 else 0) ≤ 20 * K * (u^((2:ℝ)/3) + u^2 + (Nn L)^(-(1/4):ℝ)) := by
  classical
  have hNp := Nn_pos (L := L)
  let Sh : Finset (Site L) := Finset.univ.filter fun p => u/2 < pinf p ∧ pinf p ≤ u
  let W : Bool → Finset (Site L) := fun j => Sh.filter fun p => u/2 < |pj p j| ∧ 4 / Nn L ≤ ‖act (bp D.bF p) χ‖^2
  have w := fun j => wedge_one hD hK hKe hKb hK4 hCe hCb hs hm he0 he1 hB h5 j hu hu2 (W j) (fun p hp => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hp; exact ⟨(Finset.mem_filter.mp a).2, b⟩)
  have hc := shell_card hu Sh fun p hp => (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_filter]
  have each : ∀ p ∈ Sh, ‖act (bp D.bF p) χ‖^2 ≤ (if p ∈ W false then ‖act (bp D.bF p) χ‖^2 else 0) + (if p ∈ W true then ‖act (bp D.bF p) χ‖^2 else 0) + 4 / Nn L := by
    intro p hp
    have h4 : 0 < 4 / Nn L := by positivity
    have nn : ∀ j, 0 ≤ (if p ∈ W j then ‖act (bp D.bF p) χ‖^2 else 0) := fun j => by split_ifs; exacts [sq_nonneg _, le_rfl]
    by_cases h : 4 / Nn L ≤ ‖act (bp D.bF p) χ‖^2
    · obtain ⟨j, hj⟩ : ∃ j, u/2 < |pj p j| := by
        have := (Finset.mem_filter.mp hp).2.1; unfold pinf at this
        rcases lt_max_iff.mp this with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      have hm' : p ∈ W j := Finset.mem_filter.mpr ⟨hp, hj, h⟩
      cases j
      · rw [if_pos hm']; linarith [nn true]
      · rw [if_pos hm']; linarith [nn false]
    · linarith [nn false, nn true]
  have s1 := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s1
  have s2 : ∀ j, ∑ p ∈ Sh, (if p ∈ W j then ‖act (bp D.bF p) χ‖^2 else 0) = ∑ p ∈ W j, ‖act (bp D.bF p) χ‖^2 := by
    intro j; rw [← Finset.sum_filter]; congr 1; ext p; simp only [Finset.mem_filter, W]; tauto
  rw [s2, s2] at s1
  have s3 : (Sh.card:ℝ) * (4 / Nn L) ≤ 4 * u^2 := by
    calc _ ≤ u^2 * Nn L * (4 / Nn L) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  have a := w false; have b := w true
  have p1 : 0 ≤ u^((2:ℝ)/3) := Real.rpow_nonneg hu.le _
  have p2 : 0 ≤ (Nn L)^(-(1/4):ℝ) := Real.rpow_nonneg hNp.le _
  have k0 : 0 ≤ K := by linarith
  have q1 := mul_nonneg k0 p1; have q2 := mul_nonneg k0 p2
  have q3 : u^2 ≤ K * u^2 := by nlinarith [sq_nonneg u]
  refine s1.trans ?_
  nlinarith
end One

/-- **`Wedge` of FH.I_Modes is a consequence of Lemmas I.1, I.3 and I.4.** -/
theorem wedge_proof {D : Local} (hD : D.Good) {CT Ctr c Cβ C1 ε1 C3 ε3 : ℝ} (hc : 0 < c) (hCT : 0 ≤ CT) (hCtr : 0 ≤ Ctr) (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3)
    (h1 : I_1' D C1 ε1) (h3 : I_3 D Ctr C3 ε3) :
    Wedge D CT Ctr c Cβ (20 * (200 + CT + 8 * Ctr + 12 * C1 + 12 * C1 * C3)) (min (min ε1 ε3) 1) := by
  intro ε h0 hl
  have l1 : ε < ε1 := hl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l3 : ε < ε3 := hl.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l0 : ε < 1 := hl.trans_le (min_le_right _ _)
  obtain ⟨Λ, h3'⟩ := h3 ε h0 l3
  refine ⟨max (max Λ (⌈16 / c⌉₊ + 1)) 4, fun L nz hev hL μ hin ω hω u hu hu2 => ?_⟩
  obtain ⟨hμ, hT, htr⟩ := hin
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have h5 : I5at D (CT + 1) ε μ L := I_4_of D hc ε h0 L nz hev ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) μ hT
  have h3L := h3' L nz hev ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) μ hμ htr
  have one : ∀ χ ∈ GG D L ε μ, IsMom L χ → ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then (ex (vst χ) ((bp D.bF p)ᴴ * bp D.bF p)).re else 0)
      ≤ 20 * (200 + CT + 8 * Ctr + 12 * C1 + 12 * C1 * C3) * (u^((2:ℝ)/3) + u^2 + (Nn L)^(-(1/4):ℝ)) := by
    intro χ hχ hm
    have hq := (h3L (vst χ) (Or.inl ⟨χ, hχ, hm, rfl⟩)).1
    have hq' : ∀ x, (ev χ (D.qF x)).re ≤ C3 * ε^2 * ε := by
      intro x
      have := hq x
      have e : ex (vst χ) (D.qF x) = ev χ (D.qF x) := by
        unfold ex ev; rw [trace_mul_comm, PiLp.inner_apply, trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [diag_apply, mul_apply, act_apply, RCLike.inner_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold vst; ring
      rwa [e] at this
    simp only [ex_vst' hD]
    have hcc : 0 ≤ C1 * C3 := mul_nonneg hC1 hC3
    refine shell_one hD (Cb := 66 + 4 * C1 + 4 * (C1 * C3)) (Ce := Ctr) (C4 := CT + 1) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hCtr (by positivity)
      hχ hm htr.1 htr.2 (fun p => ?_) h5 hu hu2
    refine (bracket_bound hD h1 h0 l1 hev hL4 hm.1 hq' p _).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nn_pos).le
    have a1 : 4 * C1 * ε ≤ 4 * C1 := by nlinarith
    have a2 : 4 * (C1 / ε) * (C3 * ε^2 * ε) = 4 * (C1 * C3) * ε^2 := by field_simp
    have a3 : ε^2 ≤ 1 := by nlinarith
    rw [a2]; nlinarith
  rcases hω with ⟨χ, hχ, hm, rfl⟩ | hρ
  · exact one χ hχ hm
  · obtain ⟨d, χ, hd, -, hχ, rfl⟩ := mom_basis hD hev ε μ hρ
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have lin : ∀ A : FOp L, (ex (((d:ℂ)⁻¹) • ∑ i, vst (χ i)) A).re = (d:ℝ)⁻¹ * ∑ i, (ex (vst (χ i)) A).re := by
      intro A
      have : ex (((d:ℂ)⁻¹) • ∑ i, vst (χ i)) A = (((d:ℝ)⁻¹ : ℝ):ℂ) * ∑ i, ex (vst (χ i)) A := by
        unfold ex; rw [smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum, smul_eq_mul]; push_cast; rfl
      rw [this, Complex.re_ofReal_mul, Complex.re_sum]
    have sw : ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then (ex (((d:ℂ)⁻¹) • ∑ i, vst (χ i)) ((bp D.bF p)ᴴ * bp D.bF p)).re else 0) =
        (d:ℝ)⁻¹ * ∑ i, ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then (ex (vst (χ i)) ((bp D.bF p)ᴴ * bp D.bF p)).re else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · exact lin _
      · simp
    rw [sw]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one (χ i) (hχ i).1 (hχ i).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc _ ≤ (d:ℝ)⁻¹ * (d * _) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
/-- **Lemma I.5**, proved from Lemma I.1 (corrected) and Lemma I.3 -/
theorem I_5_proof {D : Local} (hD : D.Good) {CT Ctr c Cβ C1 ε1 C3 ε3 : ℝ} (hc : 0 < c) (hCT : 0 ≤ CT) (hCtr : 0 ≤ Ctr) (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3)
    (h1 : I_1' D C1 ε1) (h3 : I_3 D Ctr C3 ε3) :
    I_5 D CT Ctr c Cβ (3 * (20 * (200 + CT + 8 * Ctr + 12 * C1 + 12 * C1 * C3))) (min (min ε1 ε3) 1) :=
  I_5_of D (by have := mul_nonneg hC1 hC3; positivity) (wedge_proof hD hc hCT hCtr hC1 hC3 h1 h3)
/-- **Theorem I.16** with fewer assumptions: `I_5` and `hcov` are now proved -/
theorem I_16_of' {D : Local} (hD : D.Good) {CT Ctr c Cβ εH C1 ε1 C3 ε3 C13 ε13 C14 ε14 : ℝ} (hc : 0 < c) (hCT : 0 ≤ CT) (hCtr : 0 ≤ Ctr)
    (hε : 0 < εH ∧ 0 < ε1 ∧ 0 < ε3 ∧ 0 < ε13 ∧ 0 < ε14) (hC : 0 ≤ C1 ∧ 0 ≤ C3 ∧ 0 ≤ C13 ∧ 0 ≤ C14)
    (hH : HInput D CT Ctr c Cβ εH) (h1 : I_1' D C1 ε1) (h2 : I_2 D) (h3 : I_3 D Ctr C3 ε3) (h11 : I_11) (h12 : I_12)
    (h13 : I_13 D Ctr C13 ε13) (h14 : I_14 D Ctr C14 ε14) (h15 : I_15) : I_16 D :=
  I_16_of D hD.dbound ⟨hε.1, hε.2.2.1, lt_min (lt_min hε.2.1 hε.2.2.1) one_pos, hε.2.2.2.1, hε.2.2.2.2⟩
    ⟨hC.2.1, by have := hC.2.1; have := hC.1; positivity, hC.2.2.1, hC.2.2.2⟩ hH h2 h3
    (I_5_proof hD hc hCT hCtr hC.1 hC.2.1 h1 h3) h11 h12 h13 h14 h15 (hcov_proof hD)
#print axioms wedge_proof
#print axioms I_5_proof
#print axioms I_16_of'
end FH.HR
