/-
FH.HX_I8: Lemma I.8 (infrared inequality) proved: `I_8_proof : I_8`.
Deviations from the text (constants only): the real modes are `(cos + sin)(q·x)/√N`, indexed by all `q`; `N⁻¹∑ d^{-1/2} ≤ 2` in place of 1;
error `4NV²` in place of `2NV²`.  The total additive error stays below `1.6e-5 < 4e-5`.
-/
import FH.HX_Dist
import FH.HX_Scal

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L]

/-! ## a real orthonormal basis indexed by all momenta -/
def hf (q x : Site L) : ℝ := (Real.cos (pdot q x) + Real.sin (pdot q x)) / Real.sqrt (Nn L)
lemma hf_chi (q x : Site L) : hf q x = ((chi q x).re + (chi q x).im) / Real.sqrt (Nn L) := by unfold hf; rw [cos_chi, sin_chi']
lemma hf_mul (q q' x x' : Site L) : hf q x * hf q' x' = ((conj (chi q x) * chi q' x').re + (chi q x * chi q' x').im) / Nn L := by
  rw [hf_chi, hf_chi, div_mul_div_comm, Real.mul_self_sqrt Nn_pos.le]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
lemma hf_corr (q r : Site L) : ∑ x, hf q x * hf q (x + r) = Real.cos (pdot q r) := by
  have hN := (Nn_pos (L := L)).ne'
  simp only [hf_mul]; rw [← Finset.sum_div, Finset.sum_add_distrib]
  have A : ∑ x : Site L, (conj (chi q x) * chi q (x + r)).re = Nn L * Real.cos (pdot q r) := by
    have : ∀ x, conj (chi q x) * chi q (x + r) = chi q r := fun x => by rw [chi_add, ← mul_assoc, chi_unit, one_mul]
    simp only [this]; rw [Finset.sum_const, Finset.card_univ, ← cos_chi, nsmul_eq_mul]; congr 1
    have := card_site (L := L); exact_mod_cast this
  have B : ∑ x : Site L, (chi q x * chi q (x + r)).im = 0 := by
    have : ∀ x, chi q x * chi q (x + r) = chi (q + q) x * chi q r := fun x => by rw [chi_add, chi_add', mul_assoc]
    simp only [this]; rw [← Complex.im_sum, ← Finset.sum_mul, chi_sum_x]
    split_ifs with h
    · have h2 : conj (chi q r) * chi q r = 1 := chi_unit q r
      have h3 : chi q r * chi q r = 1 := by rw [← chi_add', h, chi_symm, chi_zero]
      have h4 : conj (chi q r) = chi q r := by
        calc _ = conj (chi q r) * (chi q r * chi q r) := by rw [h3, mul_one]
          _ = _ := by rw [← mul_assoc, h2, one_mul]
      have := congrArg Complex.im h4; rw [Complex.conj_im] at this
      rw [Complex.im_ofReal_mul, show (chi q r).im = 0 by linarith, mul_zero]
    · simp
  rw [A, B]; field_simp; ring
lemma hf_orth (q q' : Site L) : ∑ x, hf q x * hf q' x = if q = q' then 1 else 0 := by
  have hN := (Nn_pos (L := L)).ne'
  by_cases h : q = q'
  · subst h; have := hf_corr q 0; simp only [add_zero] at this; rw [this, if_pos rfl, cos_chi, chi_zero]; rfl
  simp only [hf_mul]; rw [← Finset.sum_div, Finset.sum_add_distrib, if_neg h, ← Complex.re_sum, ← Complex.im_sum]
  have a : ∀ x : Site L, conj (chi q x) * chi q' x = chi (q' - q) x := fun x => by
    have : chi q' x = chi (q' - q) x * chi q x := by rw [← chi_add', sub_add_cancel]
    rw [this, mul_left_comm, chi_unit, mul_one]
  have b : ∀ x : Site L, chi q x * chi q' x = chi (q + q') x := fun x => by rw [chi_add']
  simp only [a, b]; rw [chi_sum_x, chi_sum_x, if_neg (sub_ne_zero.mpr (Ne.symm h))]; split_ifs <;> simp
lemma hf_sq (q x : Site L) : hf q x ^ 2 ≤ 2 / Nn L := by
  unfold hf; rw [div_pow, Real.sq_sqrt Nn_pos.le]
  have := Nn_pos (L := L); gcongr
  nlinarith [Real.sin_sq_add_cos_sq (pdot q x), sq_nonneg (Real.cos (pdot q x) - Real.sin (pdot q x))]
lemma hf_lapl (q x : Site L) : lapl (hf q) x = dq q * hf q x := by
  have k : ∀ j, hf q (x + e1 L j) + hf q (x - e1 L j) = 2 * Real.cos (pj q j) * hf q x := by
    intro j; rw [hf_chi, hf_chi, hf_chi, cos_pj, cos_chi, sub_eq_add_neg, chi_add, chi_add, ← chi_conj]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  unfold lapl dq gam; rw [Fintype.sum_bool]
  have a := k true; have b := k false; linarith
lemma lapl_sumJ (J : Finset (Site L)) (a : Site L → ℝ) (x : Site L) : lapl (fun x => ∑ q ∈ J, a q * hf q x) x = ∑ q ∈ J, a q * (dq q * hf q x) := by
  unfold lapl; rw [Fintype.sum_bool]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hf_lapl]; unfold lapl; rw [Fintype.sum_bool]; ring

/-! ## second moments and double brackets for functions with the correlation of a mode -/
lemma mode_v {σ : SOp L} (hσ : Symm σ) {f : Site L → ℝ} {q : Site L} (mc : ∀ r, ∑ x, f x * f (x + r) = Real.cos (pdot q r)) : (ex σ (OO f * OO f)).re = vq σ q := by
  unfold OO; rw [Finset.sum_mul, ex_sum', Complex.re_sum]
  have : ∀ x : Site L, (ex σ ((f x : ℂ) • S1 x * ∑ y, (f y : ℂ) • S1 y)).re = ∑ r, f x * f (x + r) * Gc σ r := by
    intro x; rw [Finset.mul_sum, ex_sum', Complex.re_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_smul_comm, ex_smul', ex11G hσ]; simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [this]; rw [Finset.sum_comm, vq_G]
  exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul, mc]
lemma mode_F {σ : SOp L} (hσ : Symm σ) (h4 : 4 ≤ L) {f : Site L → ℝ} {q : Site L} (mc : ∀ r, ∑ x, f x * f (x + r) = Real.cos (pdot q r)) :
    (ex σ (brk (OO f) (brk (HX L) (OO f)))).re = eσ σ - 4 * zσ σ * gam q := by
  have gq : ∀ q : Site L, gam q = (Real.cos (pdot q (e1 L false)) + Real.cos (pdot q (e1 L true))) / 2 := fun q => by unfold gam; rw [cos_pj, cos_pj]
  have lin : brk (OO f) (brk (HX L) (OO f)) = ∑ e : Link L, brk (OO f) (brk (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) (OO f)) := by
    rw [HX_S h4, brk_suml, brk_sumr]
  have z1 : ∀ e : Link L, (ex σ (S3 e.fst * S3 e.snd)).re = zσ σ := fun e => by
    unfold S3; rw [ex_edge hσ]; unfold zσ; rw [s3_S, s3_S]; rfl
  rw [lin, ex_sum', Complex.re_sum]
  have t : ∀ e : Link L, (ex σ (brk (OO f) (brk (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) (OO f)))).re =
      (f e.fst^2 + f e.snd^2) * Gc σ (e1 L false) - 2 * (f e.fst * f e.snd) * zσ σ := by
    intro e; rw [dbl, ex_sub', ex_smul', ex_smul', Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, z1, ex22 hσ, ex11G hσ,
      show e.snd - e.fst = e1 L e.2 by simp [Link.fst, Link.snd], G_e hσ, Complex.ofReal_re]
  simp only [t]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have n1 : ∑ x, f x * f x = 1 := by have := mc 0; simp only [add_zero] at this; rw [this, cos_chi, chi_zero]; rfl
  have s1 : ∑ e : Link L, (f e.fst^2 + f e.snd^2) = 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ j : Bool, ∑ x : Site L, (f (Link.fst (x, j))^2 + f (Link.snd (x, j))^2) = 2 := by
      intro j; rw [Finset.sum_add_distrib]
      have a : ∑ x : Site L, f (Link.fst (x, j))^2 = 1 := by rw [← n1]; exact Finset.sum_congr rfl fun x _ => by show f x ^ 2 = _; ring
      have b : ∑ x : Site L, f (Link.snd (x, j))^2 = 1 := by
        rw [← n1]; rw [← Equiv.sum_comp (Equiv.addRight (e1 L j)) (fun x => f x * f x)]; exact Finset.sum_congr rfl fun x _ => by show f (x + e1 L j) ^ 2 = f (x + e1 L j) * f (x + e1 L j); ring
      rw [a, b]; norm_num
    simp only [this]; simp; norm_num
  have s2 : ∑ e : Link L, f e.fst * f e.snd = 2 * gam q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, gq]
    have : ∀ j : Bool, ∑ x : Site L, f (Link.fst (x, j)) * f (Link.snd (x, j)) = Real.cos (pdot q (e1 L j)) := fun j => mc (e1 L j)
    rw [this, this]; ring
  rw [s1, s2, eσ_G hσ h4]; ring

/-! ## the lattice sum -/
lemma mx_half (q : Site L) : 2 * mx q ≤ L := by
  have h1 := rep_bd q.1; have h2 := rep_bd q.2
  have a1 : 2 * (rep L q.1).natAbs ≤ L := by
    have : (2:ℝ) * ((rep L q.1).natAbs : ℝ) ≤ L := by rw [Nat.cast_natAbs]; push_cast; exact h1
    exact_mod_cast this
  have a2 : 2 * (rep L q.2).natAbs ≤ L := by
    have : (2:ℝ) * ((rep L q.2).natAbs : ℝ) ≤ L := by rw [Nat.cast_natAbs]; push_cast; exact h2
    exact_mod_cast this
  unfold mx; omega
lemma sum_dinv : ∑ q : Site L, (if q = 0 then 0 else 1 / Real.sqrt (dq q)) ≤ 2 * Nn L := by
  have hL := Lpos (L := L)
  have pt : ∀ q : Site L, (if q = 0 then 0 else 1 / Real.sqrt (dq q)) ≤ if mx q = 0 then 0 else L / (3 * (mx q : ℝ)) := by
    intro q; by_cases h : q = 0
    · rw [if_pos h]; split_ifs <;> positivity
    · have hm := mx_pos h
      rw [if_neg h, if_neg (by omega)]
      have hg := gam_mx q
      have m0 : (0:ℝ) < mx q := by exact_mod_cast hm
      have : (3 * (mx q : ℝ) / L)^2 ≤ dq q := by
        unfold dq; rw [div_pow, mul_pow]
        have : 9/4 * (mx q : ℝ)^2 / (L:ℝ)^2 * 4 = 3^2 * (mx q : ℝ)^2 / (L:ℝ)^2 := by ring
        linarith
      have h2 : 3 * (mx q : ℝ) / L ≤ Real.sqrt (dq q) := Real.le_sqrt_of_sq_le this
      calc _ ≤ 1 / (3 * (mx q : ℝ) / L) := one_div_le_one_div_of_le (by positivity) h2
        _ = _ := by rw [one_div_div]
  refine (Finset.sum_le_sum fun q _ => pt q).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (L/2+1)) (g := mx) (fun q _ => Finset.mem_range.mpr (by have := mx_half q; omega))]
  have e1 : ∀ m ∈ Finset.range (L/2+1), ∑ q ∈ Finset.univ.filter (fun q : Site L => mx q = m), (if mx q = 0 then 0 else L / (3 * (mx q : ℝ))) ≤ if m = 0 then 0 else 4 * (L:ℝ) := by
    intro m _
    rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
    by_cases h0 : m = 0
    · subst h0; simp
    rw [if_neg h0, if_neg h0]
    have := card_mx (L := L) m
    have h1 : (Finset.univ.filter fun q : Site L => mx q = m).card ≤ 12 * m := by omega
    have h2 : ((Finset.univ.filter fun q : Site L => mx q = m).card : ℝ) ≤ 12 * m := by exact_mod_cast h1
    have m0 : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc _ ≤ 12 * (m:ℝ) * (L / (3 * m)) := by gcongr
      _ = _ := by field_simp; norm_num
  refine (Finset.sum_le_sum e1).trans ?_
  rw [Finset.sum_range_succ']; simp only [Nat.succ_ne_zero, if_false, if_true, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ((L/2 : ℕ) : ℝ) ≤ L / 2 := Nat.cast_div_le
  unfold Nn; nlinarith
lemma gam_one {q : Site L} (h : gam q = 1) : q = 0 := by
  by_contra hq; have := dq_pos hq; unfold dq at this; linarith

lemma sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
theorem I_8_core (hE : Even L) (h4 : 4 ≤ L) {σ : SOp L} (hσ : Symm σ) {δ : ℝ} (hδ : exc σ ≤ δ) (J : Finset (Site L)) (c l : Site L → ℝ) (hJ : ∀ q ∈ J, q ≠ 0)
    (hl : ∀ q ∈ J, 0 < l q) {A : ℝ} (hA : ∑ q ∈ J, l q / Nn L ≤ A) :
    ∑ q ∈ J, (c q * vq σ q - c q ^ 2 / dq q / 2 * (vq σ q + 1 / l q)) ≤ Nn L * δ + ∑ q ∈ J, l q / 8 * (eσ σ - 4 * zσ σ * gam q) + Nn L * (A^2 / 4) := by
  have hN := Nn_pos (L := L)
  have hst := cV_st hσ.st
  have key := meas hst J (fun q s => ov (hf q) s) c (fun q => c q ^ 2 / dq q) l hl (H := cV (HX L)) (EX L) (fun y v => ?_)
  · have dis := disturb hst J l hl (fun q s => ov (hf q) s) (H := cV (HX L)) (Finset.univ : Finset (Link L)) (fun e => fl2 e.fst e.snd) (fun e => fl2_inj _ _)
      (fun s s' h => cV_HX_off h4 h) A (fun e _ s => ?_)
    · have v1 : ∀ q, ∑ s, (cV σ s s).re * ov (hf q) s ^ 2 = vq σ q := by
        intro q; rw [← mode_v hσ (hf_corr q), ← cV_ex, cV_mul, cV_O, diagonal_mul_diagonal]
        unfold ex; rw [trace, Complex.re_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [diag_apply, mul_diagonal, ← Complex.ofReal_mul, Complex.re_mul_ofReal]; ring
      have F1 : ∀ q, (ex (cV σ) (brk (diagonal fun s => (ov (hf q) s : ℂ)) (brk (cV (HX L)) (diagonal fun s => (ov (hf q) s : ℂ))))).re = eσ σ - 4 * zσ σ * gam q := by
        intro q; rw [← cV_O, ← cV_brk, ← cV_brk, cV_ex, mode_F hσ h4 (hf_corr q)]
      simp only [v1] at key
      simp only [F1, cV_ex] at dis
      have cl : ((Finset.univ : Finset (Link L)).card : ℝ) = 2 * Nn L := by rw [← cardLink hσ]; simp
      rw [cl] at dis
      have he : (ex σ (HX L)).re ≤ EX L + Nn L * δ := by unfold exc at hδ; rw [div_le_iff₀ hN] at hδ; linarith
      have := key.trans dis; linarith
    · have hne : e.fst ≠ e.snd := by
        intro h; have h0 : e1 L e.2 = 0 := by simpa [Link.fst, Link.snd] using h
        haveI : Fact (1 < L) := ⟨by omega⟩
        cases h2 : e.2 <;> rw [h2] at h0 <;> simp [e1] at h0
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) hA
      have a := ov_fl hne (hf q) s; have b1 := hf_sq q e.fst; have b2 := hf_sq q e.snd
      have : (ov (hf q) s - ov (hf q) (fl2 e.fst e.snd s))^2 ≤ 8 / Nn L := by
        have : 8 / Nn L = 2 * (2 / Nn L + 2 / Nn L) := by ring
        linarith
      calc _ ≤ l q * (8 / Nn L) / 8 := by have := (hl q hq).le; gcongr
        _ = _ := by ring
  · have f1 := field1 hE h4 (fun x => ∑ q ∈ J, (c q * y q) * hf q x) (fun x => ∑ q ∈ J, (c q / dq q * y q) * hf q x) (fun x => by
      rw [lapl_sumJ]; refine Finset.sum_congr rfl fun q hq => ?_
      have := (dq_pos (hJ q hq)).ne'; field_simp) (act (Vh L) v)
    have nv : ‖act (Vh L) v‖^2 = ‖v‖^2 := by
      have a : (inner ℂ (act (Vh L) v) (act (Vh L) v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, Vh_u, act_one]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at a; exact_mod_cast a
    have ga : ∑ x, (∑ q ∈ J, (c q * y q) * hf q x) * (∑ q ∈ J, (c q / dq q * y q) * hf q x) = ∑ q ∈ J, c q ^ 2 / dq q * y q ^ 2 := by
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single q]
      · have : ∀ x, c q * y q * hf q x * (c q / dq q * y q * hf q x) = c q ^ 2 / dq q * y q ^ 2 * (hf q x * hf q x) := fun x => by ring
        simp only [this]; rw [← Finset.mul_sum, hf_orth, if_pos rfl, mul_one]
      · intro q' _ hq'
        have : ∀ x, c q * y q * hf q x * (c q' / dq q' * y q' * hf q' x) = c q * y q * (c q' / dq q' * y q') * (hf q x * hf q' x) := fun x => by ring
        simp only [this]; rw [← Finset.mul_sum, hf_orth, if_neg (Ne.symm hq'), mul_zero]
      · intro h; exact absurd hq h
    rw [nv, ga] at f1
    refine f1.trans (le_of_eq ?_)
    have dg : (diagonal fun s => ((∑ q ∈ J, c q * y q * ov (hf q) s : ℝ) : ℂ)) = cV (OO fun x => ∑ q ∈ J, (c q * y q) * hf q x) := by
      rw [cV_O]; congr 1; funext s; congr 1
      unfold ov; simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∀ A : SOp L, ev v (cV A) = ev (act (Vh L) v) A := fun A => by unfold ev cV; rw [mul_assoc, act_mul, act_mul, ← inner_act_left]
    rw [dg, ← cV_sub, e2]; unfold OO; simp only [s1_S]

set_option maxHeartbeats 2000000 in
theorem I_8_proof : I_8 := by
  intro L nz hE hN7 σ δ hσ hδ h0 h26 G hG hGe hG0 h18 B hB
  have h4 : 4 ≤ L := by
    by_contra h
    have : (L:ℝ) ≤ 3 := by exact_mod_cast (show L ≤ 3 by omega)
    unfold Nn at hN7; nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hN := Nn_pos (L := L)
  obtain ⟨-, -, -, -, h5, h6, h7, -⟩ := I_7_proof L nz hE h4 σ δ hσ hδ
  set e := eσ σ with he
  set z := zσ σ with hz
  have hE0 : 0 < e + 2 * δ := by linarith
  set r := -(4 * z / (e + 2 * δ)) with hr
  have hr1 : |r| ≤ 1 := by rw [hr, abs_neg, abs_div, abs_of_pos hE0, div_le_one hE0]; exact h7
  rw [abs_le] at hr1
  have hs : (1 - 4 * z / (e + 2 * δ)) / 2 = (1 + r) / 2 := by rw [hr]; ring
  have hz4 : (e + 2 * δ) * r = -(4 * z) := by rw [hr]; field_simp
  intro s
  have hs' : s = (1 + r) / 2 := hs
  refine ⟨by rw [hs']; linarith, by rw [hs']; linarith, fun hscal => ?_⟩
  have g1 : ∀ q : Site L, gam q ≤ 1 := gam_le
  have g2 : ∀ q : Site L, -1 ≤ gam q := neg_gam_le
  have rg : ∀ q : Site L, 0 ≤ 1 + r * gam q := fun q => by nlinarith [g1 q, g2 q, mul_nonneg (sub_nonneg.mpr hr1.2) (sub_nonneg.mpr (g1 q)), mul_nonneg (by linarith [hr1.1] : 0 ≤ 1 + r) (by linarith [g2 q] : 0 ≤ 1 + gam q)]
  have hs0 : 0 ≤ s := by rw [hs']; linarith
  have hs1 : s ≤ 1 := by rw [hs']; linarith
  have sg : ∀ q : Site L, 0 ≤ 1 + s * gam q := fun q => by nlinarith [g2 q]
  have scal0 : 0 ≤ scal G s := by
    unfold scal; refine mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun q _ => ?_)
    split_ifs
    · exact div_nonneg (mul_nonneg (hG q).1 (sg q)) (Real.sqrt_nonneg _)
    · exact le_rfl
  let η : ℝ := 1e-12
  let α : ℝ := 10^6 * δ
  have hα : 0 < α := by positivity
  let Fp : Site L → ℝ := fun q => e - 4 * z * gam q + 2 * δ + η
  have Fpe : ∀ q, Fp q = (e + 2 * δ) * (1 + r * gam q) + η := fun q => by simp only [Fp]; linear_combination (-gam q) * hz4
  have FpE : ∀ q, η ≤ Fp q := fun q => by rw [Fpe]; have := mul_nonneg hE0.le (rg q); linarith
  have η0 : 0 < η := by norm_num [η]
  have sη : Real.sqrt η = 1e-6 := by rw [show η = (1e-6)^2 by norm_num [η]]; exact Real.sqrt_sq (by norm_num)
  let J : Finset (Site L) := Finset.univ.filter fun q => 0 < G q
  have hJ : ∀ q ∈ J, q ≠ 0 := fun q hq h => by have := (Finset.mem_filter.mp hq).2; rw [h, hG0] at this; exact lt_irrefl _ this
  have hJG : ∀ q ∈ J, 0 < G q := fun q hq => (Finset.mem_filter.mp hq).2
  let c : Site L → ℝ := fun q => α * G q
  let l : Site L → ℝ := fun q => 2 * c q / (Real.sqrt (dq q) * Real.sqrt (Fp q))
  have sF : ∀ q, 1e-6 ≤ Real.sqrt (Fp q) := fun q => by rw [← sη]; exact Real.sqrt_le_sqrt (FpE q)
  have sF0 : ∀ q, 0 < Real.sqrt (Fp q) := fun q => lt_of_lt_of_le (by norm_num) (sF q)
  have sd : ∀ q : Site L, q ≠ 0 → 0 < Real.sqrt (dq q) := fun q hq => Real.sqrt_pos.mpr (dq_pos hq)
  have hl : ∀ q ∈ J, 0 < l q := fun q hq => div_pos (by have := hJG q hq; positivity) (mul_pos (sd q (hJ q hq)) (sF0 q))
  have dsum : ∑ q ∈ J, 1 / Real.sqrt (dq q) ≤ 2 * Nn L := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => (if_neg (hJ q hq)).symm)) ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (f := fun q : Site L => if q = 0 then 0 else 1 / Real.sqrt (dq q)) fun q _ _ => ?_).trans sum_dinv)
    show 0 ≤ if q = 0 then 0 else 1 / Real.sqrt (dq q)
    split_ifs <;> positivity
  have hA : ∑ q ∈ J, l q / Nn L ≤ 8 * 10^6 * α := by
    have : ∀ q ∈ J, l q / Nn L ≤ 4 * 10^6 * α / Nn L * (1 / Real.sqrt (dq q)) := fun q hq => by
      have d0 := sd q (hJ q hq)
      have : l q ≤ 4 * 10^6 * α * (1 / Real.sqrt (dq q)) := by
        simp only [l]; rw [div_le_iff₀ (mul_pos d0 (sF0 q))]
        have e1 : 4 * 10^6 * α * (1 / Real.sqrt (dq q)) * (Real.sqrt (dq q) * Real.sqrt (Fp q)) = 4 * 10^6 * α * Real.sqrt (Fp q) := by field_simp
        rw [e1]; simp only [c]; nlinarith [(hG q).2, sF q, mul_le_mul_of_nonneg_left (hG q).2 hα.le, mul_le_mul_of_nonneg_left (sF q) hα.le]
      calc _ ≤ 4 * 10^6 * α * (1 / Real.sqrt (dq q)) / Nn L := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ 4 * 10^6 * α / Nn L * (2 * Nn L) := by gcongr
      _ = _ := by field_simp; norm_num
  have core := I_8_core hE h4 hσ hδ J c l hJ hl hA
  have v0 : ∀ q, 0 ≤ vq σ q := fun q => by
    rw [← mode_v hσ (hf_corr q)]
    have h := ex_self_nonneg hσ.st (OO (hf q))
    rwa [show (OO (hf q))ᴴ = OO (hf q) by unfold OO; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, show (S1 x)ᴴ = S1 x from S1h x]; simp] at h
  -- termwise collection
  let T : Site L → ℝ := fun q => G q * Real.sqrt (Fp q) / Real.sqrt (dq q)
  have c1 : ∑ q ∈ J, (1 - 1e-6) * (c q * vq σ q) ≤ Nn L * δ + ∑ q ∈ J, α / 2 * T q + Nn L * ((8 * 10^6 * α)^2 / 4) := by
    have : ∀ q ∈ J, (1 - 1e-6) * (c q * vq σ q) - α / 2 * T q ≤ (c q * vq σ q - c q ^ 2 / dq q / 2 * (vq σ q + 1 / l q)) - l q / 8 * (e - 4 * z * gam q) := fun q hq => by
      have d0 := dq_pos (hJ q hq); have sd0 := sd q (hJ q hq); have f0 := sF0 q; have G0 := hJG q hq
      have c0 : 0 < c q := mul_pos hα G0
      have a1 : c q ^ 2 / dq q / 2 * vq σ q ≤ 1e-6 * (c q * vq σ q) := by
        have := h18 q (hJ q hq)
        calc _ = 10^6 * δ * G q / (2 * dq q) * (c q * vq σ q) := by simp only [c, α]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right this (mul_nonneg c0.le (v0 q))
      have a2 : c q ^ 2 / dq q / 2 * (1 / l q) = α / 4 * T q := by
        simp only [l, T]; rw [← Real.sq_sqrt d0.le]; simp only [Real.sqrt_sq sd0.le]; simp only [c]; field_simp; norm_num
      have a3 : l q / 8 * Fp q = α / 4 * T q := by
        have : Fp q = Real.sqrt (Fp q) ^ 2 := (Real.sq_sqrt (η0.le.trans (FpE q))).symm
        simp only [T]; rw [this]; simp only [l, Real.sqrt_sq f0.le]; simp only [c]; field_simp; norm_num
      have a4 : l q / 8 * (e - 4 * z * gam q) ≤ l q / 8 * Fp q := mul_le_mul_of_nonneg_left (by simp only [Fp]; linarith) (by have := (hl q hq).le; positivity)
      rw [mul_add, a2]; linarith
    have := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this; linarith
  have sJ : ∑ q, G q * vq σ q = ∑ q ∈ J, G q * vq σ q := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    have : ¬ 0 < G q := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [le_antisymm (not_lt.mp this) (hG q).1, zero_mul]
  -- the last sum
  set R := Real.sqrt (e + 2 * δ) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have R2 : R^2 = e + 2 * δ := Real.sq_sqrt hE0.le
  have R1 : R ≤ 1.1 := by nlinarith
  have tb : ∀ q ∈ J, 2 * T q ≤ R * (if |gam q| < 1 then G q * (1 + s * gam q) / Real.sqrt (1 - gam q ^ 2) else 0) + 4e-6 * (1 / Real.sqrt (dq q)) + (if gam q = -1 then 4 else 0) := by
    intro q hq
    have hq0 := hJ q hq; have G0 := hG q; have sd0 := sd q hq0
    have dg : dq q = 4 * (1 - gam q) := rfl
    have g3 : gam q < 1 := lt_of_le_of_ne (g1 q) fun h => hq0 (gam_one h)
    have w0 : 0 < Real.sqrt (1 - gam q) := Real.sqrt_pos.mpr (by linarith)
    have w2 : Real.sqrt (1 - gam q) ^ 2 = 1 - gam q := Real.sq_sqrt (by linarith)
    have sd2 : Real.sqrt (dq q) = 2 * Real.sqrt (1 - gam q) := by
      rw [dg, show 4 * (1 - gam q) = (2 * Real.sqrt (1 - gam q))^2 by rw [mul_pow, w2]; norm_num]; exact Real.sqrt_sq (by positivity)
    have sf : Real.sqrt (Fp q) ≤ R * Real.sqrt (1 + r * gam q) + 1e-6 := by
      rw [Fpe, ← sη, hR, ← Real.sqrt_mul hE0.le]; exact sqrt_sub (mul_nonneg hE0.le (rg q)) η0.le
    have t1 : 2 * T q ≤ G q * R * (Real.sqrt (1 + r * gam q) / Real.sqrt (1 - gam q)) + 4e-6 * (1 / Real.sqrt (dq q)) := by
      have : 2 * T q = 2 * G q * (1 / Real.sqrt (dq q)) * Real.sqrt (Fp q) := by simp only [T]; ring
      have p : 0 ≤ 1 / Real.sqrt (dq q) := by positivity
      rw [this]
      calc _ ≤ 2 * G q * (1 / Real.sqrt (dq q)) * (R * Real.sqrt (1 + r * gam q) + 1e-6) := mul_le_mul_of_nonneg_left sf (mul_nonneg (by linarith) p)
        _ = G q * R * (Real.sqrt (1 + r * gam q) / Real.sqrt (1 - gam q)) + 2e-6 * G q * (1 / Real.sqrt (dq q)) := by rw [sd2]; field_simp; ring
        _ ≤ _ := by have := mul_le_mul_of_nonneg_right G0.2 p; nlinarith
    refine t1.trans ?_
    by_cases h : gam q = -1
    · rw [if_pos h, if_neg (by rw [h]; norm_num)]
      have : Real.sqrt (1 + r * gam q) / Real.sqrt (1 - gam q) ≤ 1 := by
        rw [div_le_one w0]; apply Real.sqrt_le_sqrt; rw [h]; linarith [hr1.1]
      have : G q * R * (Real.sqrt (1 + r * gam q) / Real.sqrt (1 - gam q)) ≤ 2 * 1.1 * 1 := by
        refine mul_le_mul (mul_le_mul G0.2 R1 R0 (by norm_num)) this (by positivity) (by norm_num)
      linarith
    · have g4 : -1 < gam q := lt_of_le_of_ne (g2 q) (Ne.symm h)
      rw [if_neg h, if_pos (abs_lt.mpr ⟨g4, g3⟩), add_zero]
      have u0 : 0 < Real.sqrt (1 + gam q) := Real.sqrt_pos.mpr (by linarith)
      have ef : Real.sqrt (1 - gam q ^ 2) = Real.sqrt (1 - gam q) * Real.sqrt (1 + gam q) := by rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      have am : Real.sqrt (1 + r * gam q) * Real.sqrt (1 + gam q) ≤ 1 + s * gam q := by
        rw [← Real.sqrt_mul (rg q)]; apply Real.sqrt_le_iff.mpr; refine ⟨sg q, ?_⟩
        rw [hs']; nlinarith [sq_nonneg ((r - 1) * gam q)]
      have : Real.sqrt (1 + r * gam q) / Real.sqrt (1 - gam q) ≤ (1 + s * gam q) / Real.sqrt (1 - gam q ^ 2) := by
        rw [ef, div_le_div_iff₀ w0 (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg G0.1 R0)
      have e3 : R * (G q * (1 + s * gam q) / Real.sqrt (1 - gam q ^ 2)) = G q * R * ((1 + s * gam q) / Real.sqrt (1 - gam q ^ 2)) := by ring
      rw [e3]; linarith
  have one : ∑ q ∈ J, (if gam q = -1 then (4:ℝ) else 0) ≤ 4 := by
    have h1 : ∑ q ∈ J, (if gam q = -1 then (4:ℝ) else 0) ≤ ∑ q : Site L, (if gam q = -1 then (4:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun q _ _ => by split_ifs <;> norm_num
    refine h1.trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun q : Site L => gam q = -1).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have ha := (Finset.mem_filter.mp ha).2; have hb := (Finset.mem_filter.mp hb).2
      have pa := gam_sh hE a; have pb := gam_sh hE b
      have := (gam_one (by rw [pa, ha]; norm_num)).trans (gam_one (by rw [pb, hb]; norm_num)).symm
      exact add_right_cancel this
    have : ((Finset.univ.filter fun q : Site L => gam q = -1).card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have tsum : ∑ q ∈ J, 2 * T q ≤ R * (Nn L * scal G s) + 4e-6 * (2 * Nn L) + 4 := by
    refine (Finset.sum_le_sum tb).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ q ∈ J, (if |gam q| < 1 then G q * (1 + s * gam q) / Real.sqrt (1 - gam q ^ 2) else 0) ≤ Nn L * scal G s := by
      unfold scal; rw [mul_inv_cancel_left₀ hN.ne']
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun q _ _ => ?_
      split_ifs
      · exact div_nonneg (mul_nonneg (hG q).1 (sg q)) (Real.sqrt_nonneg _)
      · exact le_rfl
    have a := mul_le_mul_of_nonneg_left this R0
    have b := mul_le_mul_of_nonneg_left dsum (show (0:ℝ) ≤ 4e-6 by norm_num)
    linarith
  -- arithmetic
  rw [sJ]
  set X := ∑ q ∈ J, G q * vq σ q with hX
  have cX : ∑ q ∈ J, (1 - 1e-6) * (c q * vq σ q) = (1 - 1e-6) * α * X := by rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [c]; ring
  have cT : ∑ q ∈ J, α / 2 * T q = α / 4 * ∑ q ∈ J, 2 * T q := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [cX, cT] at c1
  have B0 : 0 ≤ B := scal0.trans hscal
  have c2 := mul_le_mul_of_nonneg_left (tsum.trans (add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscal hN.le) R0) _) _)) (show 0 ≤ α / 4 by positivity)
  have se : R ≤ Real.sqrt e + 2 * δ := by
    have e0 : 0 ≤ e := by linarith
    have q2 := Real.sq_sqrt e0
    have qh : 1/2 ≤ Real.sqrt e := Real.le_sqrt_of_sq_le (by linarith)
    have : R^2 ≤ (Real.sqrt e + 2 * δ)^2 := by nlinarith
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have se1 : Real.sqrt e ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h6
  have c3 : (1 - 1e-6) * (4 / Nn L * X) ≤ 4e-6 + (R * B + 8e-6 + 4 / Nn L) + 64 * 10^12 * α := by
    have : α * Nn L / 4 * ((1 - 1e-6) * (4 / Nn L * X)) ≤ α * Nn L / 4 * (4e-6 + (R * B + 8e-6 + 4 / Nn L) + 64 * 10^12 * α) := by
      have e1 : α * Nn L / 4 * ((1 - 1e-6) * (4 / Nn L * X)) = (1 - 1e-6) * α * X := by field_simp
      have e2 : α * Nn L / 4 * (4e-6 + (R * B + 8e-6 + 4 / Nn L) + 64 * 10^12 * α) = Nn L * (1e-6 * α) + α / 4 * (R * (Nn L * B) + 4e-6 * (2 * Nn L) + 4) + Nn L * ((8 * 10^6 * α)^2 / 4) := by
        field_simp; ring
      rw [e1, e2]
      have : (1e-6:ℝ) * α = δ := by simp only [α]; ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have n7 : 4 / Nn L ≤ 4e-7 := by rw [div_le_iff₀ hN]; linarith
  have aα : 64 * 10^12 * α ≤ 6.4e-7 := by simp only [α]; linarith
  have RB : R * B ≤ B * Real.sqrt e + 2 * δ := by nlinarith
  have BS : B * Real.sqrt e ≤ 1 := by nlinarith [Real.sqrt_nonneg e]
  have : 4 / Nn L * X ≤ 2 := by linarith
  linarith
#print axioms I_8_proof
end FH.HX
