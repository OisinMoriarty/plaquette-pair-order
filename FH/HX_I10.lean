/-
FH.HX_I10: Lemma I.10 (scalar bound for a displacement) proved: `I_10_proof : I_10`.
Route differs from the text: instead of the Bernstein average of degree 112 and all displacements up to 153, an LP polynomial `h` of degree (8,16)
with a kernel-checked positivity certificate (HX_CertH, HX_CertP) and walk counts for `|y|₁ ≤ 24` (HX_Mom, HX_Joint).
-/
import FH.HX_Joint
import FH.HX_CertP
import FH.HX_I9

open Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## the numerical constants -/
def c3 (k : ℕ) : ℕ := ua k ^ 3
def l3 (k : ℕ) : ℕ := la k * la k ^ 2
def l3' (k : ℕ) : ℕ := ua k * ua (k+1) ^ 2
set_option maxRecDepth 100000 in
/-- `∑_{k≤161} u_k³ - (5/8) ∑_{k≤161} u_k(u_k² - u_{k+1}²) ≤ 0.83873` -/
lemma num10 : (8 * sN c3 162 + 5 * sN l3' 162) * 100000 ≤ 8 * 83873 * SS^3 + 500000 * sN l3 162 := by decide +kernel
def U3 (K : ℕ) : ℝ := ∑ k ∈ Finset.range (K+1), uu k ^ 3
def B3 (K : ℕ) : ℝ := ∑ k ∈ Finset.range (K+1), uu k * (uu k ^ 2 - uu (k+1) ^ 2)
lemma num10r : U3 161 - 5/8 * B3 161 ≤ 0.83873 := by
  have h : (8 * ((sN c3 162 : ℕ):ℝ) + 5 * (sN l3' 162 : ℕ)) * 100000 ≤ 8 * 83873 * (SS:ℝ)^3 + 500000 * (sN l3 162 : ℕ) := by exact_mod_cast num10
  rw [sN_eq, sN_eq, sN_eq] at h; push_cast at h
  have hS := SSpos
  have p1 : ∀ k, (SS:ℝ)^3 * uu k^3 ≤ (c3 k : ℝ) := fun k => by
    unfold c3; push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hS.le (uu_pos k).le) (ua_ge k) 3
  have p2 : ∀ k, (l3 k : ℝ) - l3' k ≤ (SS:ℝ)^3 * (uu k * (uu k ^ 2 - uu (k+1) ^ 2)) := fun k => by
    have a : (l3 k : ℝ) ≤ (SS * uu k) * (SS * uu k)^2 := by
      unfold l3; push_cast; have := la_le k; have : 0 ≤ (SS:ℝ) * uu k := mul_nonneg hS.le (uu_pos k).le; gcongr
    have b : (SS * uu k) * (SS * uu (k+1))^2 ≤ (l3' k : ℝ) := by
      unfold l3'; push_cast; have := ua_ge k; have := ua_ge (k+1); have := uu_pos k; have := uu_pos (k+1); gcongr
    nlinarith
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range 162) => p1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range 162) => p2 k
  rw [← Finset.mul_sum] at s1 s2; rw [Finset.sum_sub_distrib] at s2
  have : (SS:ℝ)^3 * (U3 161 - 5/8 * B3 161) ≤ (SS:ℝ)^3 * 0.83873 := by unfold U3 B3; norm_num at *; linarith
  exact le_of_mul_le_mul_left this (pow_pos hS 3)
lemma U3_le {K : ℕ} (hK : 161 ≤ K) : U3 K ≤ U3 161 + 0.7991^3 / 18 := by
  unfold U3
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 162) (show 162 ≤ K+1 by omega), ← Finset.range_eq_Ico]
  have h2 := cube_tail (K0 := 161) (by norm_num) om9 hK
  have s18 : Real.sqrt (2*(161:ℕ)+2) = 18 := by rw [show (2*((161:ℕ):ℝ)+2) = 18^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [s18] at h2
  have : 0 ≤ 1 / Real.sqrt (2*(K:ℝ)+2) := by positivity
  have h5 : (0.7991:ℝ)^3 * (1/18 - 1 / Real.sqrt (2*(K:ℝ)+2)) ≤ 0.7991^3 / 18 := by nlinarith
  simp only [show 161 + 1 = 162 from rfl] at *; linarith

lemma pe_cont' (P : List (List ℤ)) (z : ℝ) : Continuous fun g => pe P g z := by
  induction P with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)
/-! ## the square root -/
lemma RR_up (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) * RR M t ^ 2 ≤ 1 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (1 - x) * RR M x ^ 2) (-(RR M x * ((2*M+1) * uu M * x^M))) x := by
    intro x
    have h2 := ((hasDerivAt_id x).const_sub 1).mul ((RR_der M x).pow 2)
    refine h2.congr_deriv ?_
    have := RR_ode M x; simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]; linear_combination (RR M x) * this
  have key := Convex.image_sub_le_mul_sub_of_deriv_le (D := Set.Icc 0 t) (convex_Icc 0 t) (f := fun x => (1 - x) * RR M x ^ 2) (C := 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Icc] at hx; rw [(hd x).deriv]
      have := mul_nonneg (RR_nonneg M hx.1.le) (mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2*M+1) (uu_pos M).le) (pow_nonneg hx.1.le M)); linarith)
    0 (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
  have r0 : RR M 0 = 1 := by unfold RR; rw [Finset.sum_range_succ']; simp [uu]
  simp only [r0, sub_zero, one_pow, mul_one, zero_mul] at key; linarith
/-- `(1-t) R_M(t) ≤ √(1-t)` -/
lemma sqrt_low (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) * RR M t ≤ Real.sqrt (1 - t) := by
  apply Real.le_sqrt_of_sq_le
  have := RR_up M ht h1; have h2 : 0 ≤ 1 - t := by linarith
  calc _ = (1 - t) * ((1 - t) * RR M t ^ 2) := by ring
    _ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left this h2
    _ = _ := mul_one _
/-- Taylor polynomial `1 - ∑_{k=1}^M (u_{k-1}-u_k) t^k` -/
def TT (M : ℕ) (t : ℝ) : ℝ := (1 - t) * RR M t + uu M * t^(M+1)
lemma TT_step (M : ℕ) (t : ℝ) : TT (M+1) t = TT M t - (uu M - uu (M+1)) * t^(M+1) := by
  have e2 : RR (M+1) t = RR M t + uu (M+1) * t^(M+1) := by unfold RR; rw [Finset.sum_range_succ _ (M+1)]
  unfold TT; rw [e2]; ring
lemma TT_anti (M n : ℕ) {t : ℝ} (ht : 0 ≤ t) : TT (M+n) t ≤ TT M t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← add_assoc, TT_step]; have := mul_nonneg (sub_nonneg.mpr (uu_le (M+n))) (pow_nonneg ht (M+n+1)); linarith
lemma sqrt_up (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) : Real.sqrt (1 - t) ≤ TT M t := by
  have h2 : 0 < 1 - t := by linarith
  have T0 : 0 ≤ TT M t := add_nonneg (mul_nonneg h2.le (RR_nonneg M ht)) (mul_nonneg (uu_pos M).le (pow_nonneg ht _))
  apply Real.sqrt_le_iff.mpr; refine ⟨T0, ?_⟩
  have ev : ∀ N, M ≤ N → (1 - t) * (1 - (2*(N:ℝ)+1) * t^N / (1 - t)) ≤ TT M t ^ 2 := by
    intro N hN; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    have a := RR_low (M+n) ht h1
    have b : (1 - t) * RR (M+n) t ≤ TT M t := le_trans (by unfold TT; have := mul_nonneg (uu_pos (M+n)).le (pow_nonneg ht (M+n+1)); linarith) (TT_anti M n ht)
    have c := pow_le_pow_left₀ (mul_nonneg h2.le (RR_nonneg (M+n) ht)) b 2
    calc _ ≤ (1 - t) * ((1 - t) * RR (M+n) t ^ 2) := mul_le_mul_of_nonneg_left a h2.le
      _ = ((1 - t) * RR (M+n) t)^2 := by ring
      _ ≤ _ := c
  have lim : Tendsto (fun N : ℕ => (1 - t) * (1 - (2*(N:ℝ)+1) * t^N / (1 - t))) atTop (𝓝 (1 - t)) := by
    have a := tendsto_self_mul_const_pow_of_lt_one ht h1
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one ht h1
    have c := ((a.const_mul 2).add b).div_const (1 - t)
    simp only [mul_zero, add_zero, zero_div] at c
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub c).const_mul (1 - t)
    rw [sub_zero, mul_one] at this
    exact this.congr fun N => by ring
  exact le_of_tendsto lim (eventually_atTop.mpr ⟨M, ev⟩)
lemma tk_TT (t : ℝ) : ph tk t = 2^16 * TT 8 t := by
  unfold TT RR; simp only [Finset.sum_range_succ, Finset.sum_range_zero, uu]; unfold tk ph; push_cast; norm_num; ring
lemma uk_uu (t : ℝ) : ph uk t = 2^16 * RR 8 t := by
  unfold RR; simp only [Finset.sum_range_succ, Finset.sum_range_zero, uu]; unfold uk ph; push_cast; norm_num; ring
set_option maxHeartbeats 1000000 in
lemma pc_hc (g z : ℝ) : pe pc g z = 8 * ((1 - g) * pe hc g z + 2^24 * ((1 - z) - 5/8 * (1 - g))) := by
  have e : pc = ad2 (ad2 (sc2 8 hc) ([]::sc2 (-8) hc)) [[3 * 2^24, -8 * 2^24], [5 * 2^24]] := by decide +kernel
  rw [e, pe_ad, pe_ad, pe_sc]
  have h1 : pe ([]::sc2 (-8) hc) g z = 0 + g * pe (sc2 (-8) hc) g z := rfl
  have h2 : pe [[3 * 2^24, -8 * 2^24], [5 * 2^24]] g z = (((3 * 2^24 : ℤ):ℝ) + z * (((-8 * 2^24 : ℤ):ℝ) + z * 0)) + g * ((((5 * 2^24 : ℤ):ℝ) + z * 0) + g * 0) := rfl
  rw [h1, h2, pe_sc]; push_cast; ring

section
variable {L : ℕ} [NeZero L]
lemma Zy_le (y q : Site L) : Zy y q ≤ 1 := by unfold Zy; linarith [Real.cos_le_one (pdot q y), Real.cos_le_one (pdot q (perp y))]
lemma neg_Zy_le (y q : Site L) : -1 ≤ Zy y q := by unfold Zy; linarith [Real.neg_one_le_cos (pdot q y), Real.neg_one_le_cos (pdot q (perp y))]
/-- moments with one `Z` are probabilities -/
lemma av_Z_nonneg (y : Site L) (a b : ℕ) : 0 ≤ av (fun q => gam q ^ a * Zy y q ^ b) := by
  have h := av_joint (e1 L false) (e1 L true) y (perp y) a b
  simp only [← gam_AB, ← Zy_AB] at h
  rw [h]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
lemma av_even {k : ℕ} (h : 2 * k < L) : av (fun q : Site L => gam q ^ (2*k)) = uu k ^ 2 := by
  rw [av_pow h, if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num)]
lemma av_odd {k : ℕ} (h : 2 * k + 1 < L) : av (fun q : Site L => gam q ^ (2*k+1)) = 0 := by rw [av_pow h, if_neg (by omega)]
lemma sq10 : Real.sqrt ((10^16 : ℕ) : ℝ) = 10^8 := by rw [show (((10^16 : ℕ)) : ℝ) = (10^8)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- `s = 1` -/
theorem scal_one (hE : Even L) {y : Site L} (hy : y ≠ 0) (hL : 10^18 ≤ L) (hd : 1000 * dinf y ≤ L) : scal (Gy y) 1 ≤ 0.9321 := by
  -- first part: `1 - Z`
  let a1 : ℕ → ℝ := fun k => av (fun q : Site L => gam q ^ (2*k) * Zy y q ^ 1) + av (fun q : Site L => gam q ^ (2*k+1) * Zy y q ^ 1)
  have a10 : ∀ k, 0 ≤ a1 k := fun k => add_nonneg (av_Z_nonneg y _ _) (av_Z_nonneg y _ _)
  let A1 : ℝ := ∑ k ∈ Finset.range 9, uu k * a1 k
  have p1 : scal (fun q => 1 - Zy y q) 1 ≤ (U3 (10^16) - A1) + 13 * 4 / Real.sqrt ((10^16 : ℕ) : ℝ) := by
    refine scal_split hE (by norm_num) (fun q => mul_nonneg (by linarith [Zy_le y q]) (by linarith [neg_gam_le q])) (fun q => ?_) ?_
    · nlinarith [Zy_le y q, neg_Zy_le y q, gam_le q, neg_gam_le q, mul_nonneg (sub_nonneg.mpr (Zy_le y q)) (sub_nonneg.mpr (gam_le q))]
    · have e : ∀ k ∈ Finset.range (10^16+1), uu k * av (fun q : Site L => (1 - Zy y q) * (1 + 1 * gam q) * gam q ^ (2*k)) = uu k ^ 3 - uu k * a1 k := by
        intro k hk; have hk := Finset.mem_range.mp hk
        have : ∀ q : Site L, (1 - Zy y q) * (1 + 1 * gam q) * gam q ^ (2*k) = gam q ^ (2*k) + (gam q ^ (2*k+1) + (-1) * (gam q ^ (2*k) * Zy y q ^ 1 + gam q ^ (2*k+1) * Zy y q ^ 1)) := fun q => by rw [pow_succ]; ring
        simp only [this]; rw [av_add, av_add, av_smul, av_add, av_even (by omega), av_odd (by omega)]; simp only [a1]; ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
      have : A1 ≤ ∑ k ∈ Finset.range (10^16+1), uu k * a1 k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by norm_num)) fun k _ _ => mul_nonneg (uu_pos k).le (a10 k)
      unfold U3; linarith
  -- square root from below
  have p2 : B3 161 ≤ av (fun q : Site L => Real.sqrt (1 - gam q ^ 2)) := by
    have h : av (fun q : Site L => (1 - gam q ^ 2) * RR 161 (gam q ^ 2)) = B3 161 := by
      have : ∀ q : Site L, (1 - gam q ^ 2) * RR 161 (gam q ^ 2) = ∑ k ∈ Finset.range (161+1), uu k * (gam q ^ (2*k) + (-1) * gam q ^ (2*(k+1))) := fun q => by
        unfold RR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_mul, pow_mul, pow_succ (gam q ^ 2)]; ring
      simp only [this]; rw [av_sum]; unfold B3; refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      rw [av_smul, av_add, av_smul, av_even (by omega), av_even (by omega)]; ring
    rw [← h]; exact av_mono fun q => sqrt_low 161 (sq_nonneg _) (by rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨neg_gam_le q, gam_le q⟩)
  -- the polynomial
  have p3 := av_wc (L := L) (by omega) hy hd
  have e3 : av (fun q => pe wc (gam q) (Zy y q)) = 2^40 * (av (fun q => pe hc (gam q) (Zy y q) / 2^24 * TT 8 (gam q ^ 2)) - A1) := by
    have : ∀ q : Site L, pe wc (gam q) (Zy y q) = 2^40 * (pe hc (gam q) (Zy y q) / 2^24 * TT 8 (gam q ^ 2)) + (-(2^40)) * ∑ k ∈ Finset.range 9, uu k * (gam q ^ (2*k) * Zy y q ^ 1 + gam q ^ (2*k+1) * Zy y q ^ 1) := fun q => by
      have : ∑ k ∈ Finset.range 9, uu k * (gam q ^ (2*k) * Zy y q ^ 1 + gam q ^ (2*k+1) * Zy y q ^ 1) = Zy y q * (1 + gam q) * RR 8 (gam q ^ 2) := by
        unfold RR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ, pow_mul]; ring
      rw [this, pe_wc, tk_TT, uk_uu]; ring
    simp only [this]; rw [av_add, av_smul, av_smul, av_sum]; simp only [av_smul, av_add]; ring
  rw [e3] at p3
  have p3' : av (fun q => pe hc (gam q) (Zy y q) / 2^24 * TT 8 (gam q ^ 2)) - A1 ≤ 0.06491 := by
    rw [mul_comm (0.06491:ℝ)] at p3; exact le_of_mul_le_mul_left p3 (by positivity)
  -- pointwise
  have pt : scal (Gy y) 1 ≤ scal (fun q => 1 - Zy y q) 1 + (av (fun q => pe hc (gam q) (Zy y q) / 2^24 * TT 8 (gam q ^ 2)) + (-(5/8)) * av (fun q : Site L => Real.sqrt (1 - gam q ^ 2))) := by
    have h1 : ∀ G : Site L → ℝ, scal G 1 = av (fun q => if |gam q| < 1 then G q * (1 + 1 * gam q) / Real.sqrt (1 - gam q ^ 2) else 0) := fun G => rfl
    rw [h1, h1, ← av_smul, ← av_add, ← av_add]
    refine av_mono fun q => ?_
    set g := gam q; set z := Zy y q
    have z1 := Zy_le y q; have z2 := neg_Zy_le y q
    split_ifs with h
    · have h' := abs_lt.mp h
      have t1 : g^2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr h
      have r0 : 0 < Real.sqrt (1 - g^2) := Real.sqrt_pos.mpr (by linarith)
      have r2 : Real.sqrt (1 - g^2) ^ 2 = 1 - g^2 := Real.sq_sqrt (by linarith)
      set r := Real.sqrt (1 - g^2)
      have H0 : 0 ≤ pe hc g z / 2^24 := div_nonneg (hc_nonneg h'.2.le h'.1 z1 z2) (by positivity)
      have H1 : 0 ≤ (1 - g) * (pe hc g z / 2^24) + ((1 - z) - 5/8 * (1 - g)) := by
        have := pc_nonneg h'.2.le h'.1 z1 z2; rw [pc_hc] at this; linarith
      set H := pe hc g z / 2^24
      have G1 : Gy y q ≤ (1 - z) + (1 - g) * (H - 5/8) := by
        refine max_le ?_ ?_
        · have : 3/8 + 5/8 * g - z = (1 - z) + (1 - g) * (0 - 5/8) := by ring
          show 3/8 + 5/8 * g - z ≤ _
          rw [this]; have := mul_nonneg (sub_nonneg.mpr h'.2.le) H0; linarith
        · linarith
      have T := sqrt_up 8 (sq_nonneg g) t1
      have G2 : Gy y q * (1 + 1 * g) / r ≤ (1 - z) * (1 + 1 * g) / r + (H - 5/8) * r := by
        rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ r0]
        have : (H - 5/8) * r * r = (1 - g) * (H - 5/8) * (1 + g) := by rw [mul_assoc, ← _root_.sq, r2]; ring
        rw [this]; have := mul_le_mul_of_nonneg_right G1 (show 0 ≤ 1 + g by linarith); linarith
      have := mul_le_mul_of_nonneg_left T H0
      show Gy y q * (1 + 1 * g) / r ≤ _
      linarith
    · have ab : g^2 = 1 := by
        have : |g| = 1 := le_antisymm (abs_le.mpr ⟨neg_gam_le q, gam_le q⟩) (not_lt.mp h)
        rw [← sq_abs, this]; norm_num
      have T0 : 0 ≤ TT 8 (g^2) := by rw [ab]; unfold TT; rw [one_pow, sub_self, zero_mul, zero_add, mul_one]; exact (uu_pos 8).le
      have c0 : 0 ≤ pe hc g z := by
        have key : ∀ g, -1 < g → g ≤ 1 → 0 ≤ pe hc g z := fun g a b => hc_nonneg b a z1 z2
        rcases eq_or_lt_of_le (neg_gam_le q) with h2 | h2
        · have ec : Continuous fun g => pe hc g z := pe_cont' hc z
          have := closure_minimal (show Set.Ioc (-1:ℝ) 1 ⊆ {g | 0 ≤ pe hc g z} from fun g hg => key g hg.1 hg.2) (isClosed_le continuous_const ec)
          rw [closure_Ioc (by norm_num)] at this; exact this ⟨neg_gam_le q, gam_le q⟩
        · exact key g h2 (gam_le q)
      rw [ab] at T0 ⊢; simp only [sub_self, Real.sqrt_zero, mul_zero, add_zero, zero_add]
      exact mul_nonneg (div_nonneg c0 (by norm_num)) T0
  have n := num10r; have u := U3_le (K := 10^16) (by norm_num)
  rw [sq10] at p1
  have : (0.7991:ℝ)^3 / 18 ≤ 0.028349 := by norm_num
  have : (13:ℝ) * 4 / 10^8 ≤ 1e-6 := by norm_num
  linarith

set_option maxRecDepth 100000 in
lemma numU : sN c3 162 * 1000 ≤ 1366 * SS^3 := by decide +kernel
lemma numUr : U3 161 ≤ 1.366 := by
  have h : ((sN c3 162 : ℕ):ℝ) * 1000 ≤ 1366 * (SS:ℝ)^3 := by exact_mod_cast numU
  rw [sN_eq] at h; push_cast at h
  have hS := SSpos
  have p1 : ∀ k, (SS:ℝ)^3 * uu k^3 ≤ (c3 k : ℝ) := fun k => by
    unfold c3; push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hS.le (uu_pos k).le) (ua_ge k) 3
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range 162) => p1 k
  rw [← Finset.mul_sum] at s1
  have : (SS:ℝ)^3 * U3 161 ≤ (SS:ℝ)^3 * 1.366 := by unfold U3; norm_num at *; linarith
  exact le_of_mul_le_mul_left this (pow_pos hS 3)
/-- `E Z² = 1/4` -/
lemma av_ZZ {y : Site L} (hy : y ≠ 0) (hL : 1000 ≤ L) (hd : 1000 * dinf y ≤ L) : av (fun q => Zy y q ^ 2) = 1/4 := by
  have ey : y = cs (rep L y.1) (rep L y.2) := by unfold cs; rw [rep_cast, rep_cast]
  have hne : rep L y.1 ≠ 0 ∨ rep L y.2 ≠ 0 := by by_contra hc; push_neg at hc; exact hy (Prod.ext ((rep_eq_zero _).mp hc.1) ((rep_eq_zero _).mp hc.2))
  have h := av_mom (L := L) (Y1 := rep L y.1) (Y2 := rep L y.2) hd hL (a := 0) (b := 2) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, ← ey] at h
  rw [h]
  generalize rep L y.1 = Y1 at *; generalize rep L y.2 = Y2 at *
  have z : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → cnt 0 (p * Y1 - q * Y2) (p * Y2 + q * Y1) = 0 := by
    intro p q h; apply cnt_zero
    have h7 := disp_sq p q Y1 Y2
    have a1 : 0 < p^2 + q^2 := by rcases h with h | h <;> positivity
    have a2 : 0 < Y1^2 + Y2^2 := by rcases hne with h | h <;> positivity
    have := mul_pos a1 a2
    by_contra hc
    rw [show (p * Y1 - q * Y2).natAbs + (p * Y2 + q * Y1).natAbs = 0 by omega] at h7; norm_num at h7; linarith
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · have : cnt 2 0 0 = 4 := by decide +kernel
    have h0 : cnt 0 0 0 = 1 := by decide +kernel
    simp only [zero_mul, sub_zero, add_zero]; rw [this, h0]; norm_num
  · intro q _ hq; rw [z _ _ (Or.inr hq)]; simp
  · intro h; exact absurd (Finset.mem_Icc.mpr (by norm_num)) h
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by rw [z _ _ (Or.inl hp)]; simp
  · intro h; exact absurd (Finset.mem_Icc.mpr (by norm_num)) h
/-- `s = 0`: a quadratic majorant is enough -/
theorem scal_zero (hE : Even L) {y : Site L} (hy : y ≠ 0) (hL : 10^18 ≤ L) (hd : 1000 * dinf y ≤ L) : scal (Gy y) 0 ≤ 0.9321 := by
  have G0 : ∀ q : Site L, 0 ≤ Gy y q := fun q => le_max_right _ _
  have GQ : ∀ q : Site L, Gy y q ≤ ((3/8 + 5/8 * gam q - Zy y q)^2 + 1.4 * (3/8 + 5/8 * gam q - Zy y q) + 0.49) / 2.8 := fun q => by
    rw [le_div_iff₀ (by norm_num)]; refine (mul_le_mul_of_nonneg_right (max_le_iff.mpr ⟨le_max_left _ _, le_max_right _ _⟩) (by norm_num)).trans ?_
    rcases le_total (3/8 + 5/8 * gam q - Zy y q) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (3/8 + 5/8 * gam q - Zy y q + 0.7)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (3/8 + 5/8 * gam q - Zy y q - 0.7)]
    --  [sq_nonneg (3/8 + 5/8 * gam q - Zy y q + 0.7)]
  have ev2 : ∀ (q : Site L) (k : ℕ), 0 ≤ gam q ^ (2*k) := fun q k => (even_two_mul k).pow_nonneg _
  have main : ∀ (k : ℕ), 2 * (k+1) < L → av (fun q : Site L => Gy y q * (1 + 0 * gam q) * gam q ^ (2*k)) ≤ (1.155625 * uu k ^ 2 + 25/64 * uu (k+1) ^ 2 + av (fun q : Site L => gam q ^ (2*k) * Zy y q ^ 2)) / 2.8 := by
    intro k hk
    have : ∀ q : Site L, Gy y q * (1 + 0 * gam q) * gam q ^ (2*k) ≤ (1/2.8) * (1.155625 * gam q ^ (2*k) + (25/64 * gam q ^ (2*(k+1)) + (1.34375 * gam q ^ (2*k+1) + (gam q ^ (2*k) * Zy y q ^ 2 + ((-2.15) * (gam q ^ (2*k) * Zy y q ^ 1) + (-1.25) * (gam q ^ (2*k+1) * Zy y q ^ 1)))))) := fun q => by
      have := mul_le_mul_of_nonneg_right (GQ q) (ev2 q k)
      refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
      rw [pow_succ, show 2 * (k+1) = 2*k + 1 + 1 by ring, pow_succ, pow_succ]; ring
    refine (av_mono this).trans ?_
    rw [av_smul, av_add, av_add, av_add, av_add, av_add, av_smul, av_smul, av_smul, av_smul, av_smul, av_even (by omega), av_even hk, av_odd (by omega)]
    have := av_Z_nonneg y (2*k) 1; have := av_Z_nonneg y (2*k+1) 1
    rw [one_div, inv_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ (by norm_num); linarith
  have key := scal_split (L := L) hE (G := Gy y) (s := 0) (gm := 2) (A := 0.92) (K := 10^16) (by norm_num) (fun q => by have := G0 q; nlinarith)
    (fun q => by
      have : Gy y q ≤ 2 := max_le (by linarith [gam_le q, neg_Zy_le y q]) (by norm_num)
      linarith) ?_
  · refine key.trans ?_; rw [sq10]; norm_num
  · rw [Finset.sum_range_succ']
    have t0 : uu 0 * av (fun q : Site L => Gy y q * (1 + 0 * gam q) * gam q ^ (2*0)) ≤ 0.53691 := by
      have := main 0 (by omega)
      have z2 := av_ZZ hy (by omega) hd
      simp only [mul_zero, pow_zero, one_mul] at this ⊢
      rw [z2] at this; simp only [uu] at this ⊢; norm_num at this ⊢; linarith
    have t1 : ∀ k ∈ Finset.range (10^16), uu (k+1) * av (fun q : Site L => Gy y q * (1 + 0 * gam q) * gam q ^ (2*(k+1))) ≤ 0.9095 * uu (k+1) ^ 3 := by
      intro k hk; have hk := Finset.mem_range.mp hk
      have m := main (k+1) (by omega)
      have z2 : av (fun q : Site L => gam q ^ (2*(k+1)) * Zy y q ^ 2) ≤ uu (k+1) ^ 2 := by
        rw [← av_even (L := L) (by omega)]; refine av_mono fun q => ?_
        have : Zy y q ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨neg_Zy_le y q, Zy_le y q⟩
        exact mul_le_of_le_one_right (ev2 q _) this
      have p := uu_pos (k+1)
      have z3 : uu (k+1+1) ^ 2 ≤ uu (k+1) ^ 2 := pow_le_pow_left₀ (uu_pos _).le (uu_le _) 2
      have : av (fun q : Site L => Gy y q * (1 + 0 * gam q) * gam q ^ (2*(k+1))) ≤ 0.9095 * uu (k+1) ^ 2 := by
        refine m.trans ?_; rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg (uu (k+1))]
      calc _ ≤ uu (k+1) * (0.9095 * uu (k+1) ^ 2) := mul_le_mul_of_nonneg_left this p.le
        _ = _ := by ring
    have s1 := Finset.sum_le_sum t1
    rw [← Finset.mul_sum] at s1
    have u : U3 (10^16) = ∑ k ∈ Finset.range (10^16), uu (k+1) ^ 3 + 1 := by unfold U3; rw [Finset.sum_range_succ']; simp [uu]
    have u2 := U3_le (K := 10^16) (by norm_num); have u3 := numUr
    have v : (0.7991:ℝ)^3 / 18 ≤ 0.028349 := by norm_num
    generalize ∑ k ∈ Finset.range (10^16), uu (k+1) ^ 3 = S at u s1
    generalize U3 (10^16) = U at u u2
    have : S ≤ 0.394349 := by linarith
    refine (add_le_add s1 t0).trans ?_; linarith
theorem I_10_proof : I_10 := by
  intro L nz hE y hy hL hd s h0 h1
  have a := scal_zero hE hy hL hd; have b := scal_one hE hy hL hd
  have e : scal (Gy y) s = (1 - s) * scal (Gy y) 0 + s * scal (Gy y) 1 := by
    unfold scal; rw [mul_left_comm, mul_left_comm s, ← mul_add, Finset.mul_sum (f := fun q : Site L => if |gam q| < 1 then Gy y q * (1 + 0 * gam q) / Real.sqrt (1 - gam q ^ 2) else 0), Finset.mul_sum (f := fun q : Site L => if |gam q| < 1 then Gy y q * (1 + 1 * gam q) / Real.sqrt (1 - gam q ^ 2) else 0), ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · ring
    · ring
  rw [e]; nlinarith
end
#print axioms I_10_proof
end FH.HX
