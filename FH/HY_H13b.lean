/-
FH.HY_H13b: (1) the finite-dimensional identity behind (H22): `h ↦ Tr e^{-β(Y-hF)}` has second derivative `β χ_F Z` at 0 (`chi_first`, `chi_second`). PROVED.
(2) Lemma H.11: its second clause (the dyadic sums, "Finally …") PROVED (`h11_dyadic`), and its last clause ("telescopes along a path") reduced to the first (`h11_last`).
No axioms, no `sorry`.
-/
import FH.HY_H13a
open MeasureTheory Matrix Filter Topology FH.HI FH.HR FH.HX FH.HX.Pm
set_option linter.all false
noncomputable section
namespace FH.HY
section chi
variable {n : Type} [Fintype n] [DecidableEq n]
/-- `(p(h) - p(0))/h` for `p(h) = Re Tr(X e^{-β(Y-hF)})` is an integral that is continuous in `h` -/
theorem chi_slope {Y F : Matrix n n ℂ} (hY : Herm Y) (hF : Herm F) (β : ℝ) (X : Matrix n n ℂ) (h0 : ℝ) :
    HasDerivAt (fun h : ℝ => (X * gexp β (Y - (h:ℂ) • F)).trace.re) (∫ s in (0:ℝ)..β, (X * (gexp (β - s) (Y - (h0:ℂ) • F) * F * gexp s (Y - (h0:ℂ) • F))).trace.re) h0 := by
  have hYh : ∀ h : ℝ, Herm (Y - (h:ℂ) • F) := fun h => hY.sub (hF.rsmul h)
  let g : ℝ → ℝ → ℝ := fun h s => (X * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • (Y - (h0:ℂ) • F)))).trace.re
  have gct : Continuous (Function.uncurry g) := by
    refine Complex.continuous_re.comp (Continuous.matrix_trace (Continuous.matrix_mul continuous_const (Continuous.matrix_mul (Continuous.matrix_mul (E_c ?_) continuous_const) (E_c ?_))))
    · fun_prop
    · fun_prop
  have Ic : Continuous fun h : ℝ => ∫ s in (0:ℝ)..β, g h s := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' gct 0 β
  have D : ∀ h : ℝ, (h - h0) * ∫ s in (0:ℝ)..β, g h s = (X * gexp β (Y - (h:ℂ) • F)).trace.re - (X * gexp β (Y - (h0:ℂ) • F)).trace.re := fun h => by
    have d := duh (A := Y - (h:ℂ) • F) (B := Y - (h0:ℂ) • F) β X
    rw [← gexp_exp (hYh h0), ← gexp_exp (hYh h)] at d
    have e : ∀ s, (X * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * (Y - (h:ℂ) • F - (Y - (h0:ℂ) • F)) * E ((-s) • (Y - (h0:ℂ) • F)))).trace = (((h0 - h : ℝ)):ℂ) * (X * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • (Y - (h0:ℂ) • F)))).trace := fun s => by
      rw [show Y - (h:ℂ) • F - (Y - (h0:ℂ) • F) = ((h0 - h : ℝ):ℂ) • F by push_cast; module, mul_smul_comm, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    simp only [e] at d
    rw [intervalIntegral.integral_const_mul] at d
    have hc : IntervalIntegrable (fun s : ℝ => (X * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • (Y - (h0:ℂ) • F)))).trace) volume 0 β := by
      refine Continuous.intervalIntegrable (Continuous.matrix_trace (Continuous.matrix_mul continuous_const (Continuous.matrix_mul (Continuous.matrix_mul (E_c ?_) continuous_const) (E_c ?_)))) _ _
      · fun_prop
      · fun_prop
    have r : (∫ s in (0:ℝ)..β, (X * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • (Y - (h0:ℂ) • F)))).trace).re = ∫ s in (0:ℝ)..β, g h s := by
      have := Complex.reCLM.intervalIntegral_comp_comm hc; exact this.symm
    have d' := congrArg Complex.re d
    rw [Complex.re_ofReal_mul, r, mul_sub, trace_sub, Complex.sub_re] at d'
    linarith
  have G0 : (∫ s in (0:ℝ)..β, (X * (gexp (β - s) (Y - (h0:ℂ) • F) * F * gexp s (Y - (h0:ℂ) • F))).trace.re) = ∫ s in (0:ℝ)..β, g h0 s := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g]; rw [gexp_exp (hYh h0), gexp_exp (hYh h0)]
  rw [G0, hasDerivAt_iff_tendsto_slope]
  refine ((Ic.tendsto h0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have : h - h0 ≠ 0 := sub_ne_zero.2 hh
  rw [slope_def_field, eq_div_iff this, ← D h]; ring
/-- first derivative -/
theorem chi_first {Y F : Matrix n n ℂ} (hY : Herm Y) (hF : Herm F) (β : ℝ) (h0 : ℝ) :
    HasDerivAt (fun h : ℝ => pf β (Y - (h:ℂ) • F)) (β * (F * gexp β (Y - (h0:ℂ) • F)).trace.re) h0 := by
  have h := chi_slope hY hF β 1 h0
  simp only [Matrix.one_mul] at h
  refine h.congr_deriv ?_
  have hY' : Herm (Y - (h0:ℂ) • F) := hY.sub (hF.rsmul h0)
  have : ∀ s, (gexp (β - s) (Y - (h0:ℂ) • F) * F * gexp s (Y - (h0:ℂ) • F)).trace.re = (F * gexp β (Y - (h0:ℂ) • F)).trace.re := fun s => by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    congr 3; unfold gexp; rw [fcal_mul hY']; congr 1; funext x; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  simp only [this]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
/-- **(H22), the exact side**: the second derivative at 0 is `β χ_F Z`, `χ_F` not centred -/
theorem chi_second [Nonempty n] {Y F : Matrix n n ℂ} (hY : Herm Y) (hF : Herm F) (β : ℝ) :
    HasDerivAt (fun h : ℝ => β * (F * gexp β (Y - (h:ℂ) • F)).trace.re) (β * (chiF β Y F * pf β Y)) 0 := by
  have h := (chi_slope hY hF β F 0).const_mul β
  refine h.congr_deriv ?_
  congr 1
  unfold chiF; rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp only
  rw [Complex.ofReal_zero, zero_smul, sub_zero]
  unfold HI.gib; rw [Complex.div_ofReal_re, div_mul_cancel₀ _ (pf_pos hY β).ne']; congr 1
  have a : gexp β Y * gexp (-s) Y = gexp (β - s) Y := by unfold gexp; rw [fcal_mul hY]; congr 1; funext x; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc _ = (gexp (β - s) Y * F * gexp s Y * F).trace := by rw [trace_mul_comm]
    _ = _ := by rw [← a]; simp only [mul_assoc]
end chi
/-! ## Lemma H.11 -/
section h11
/-- the elementary bound behind "`u ∑_{ϱ ≤ 1/a_u} log^q ≤ C`, and the part `ϱ > 1/a_u` is geometric": `u/(1+u⁸ϱ) ≤ ϱ^{-1/8}` -/
lemma u_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : u * (1 + u^8 * (2:ℝ)^k)⁻¹ ≤ ((2:ℝ) ^ (-(1/8) : ℝ))^k := by
  have p0 : (0:ℝ) < 2^k := by positivity
  have h1 : 0 < 1 + u^8 * (2:ℝ)^k := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ h1]
  have r0 : 0 < (2:ℝ) ^ (-(1/8) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have r8 : ((2:ℝ) ^ (-(1/8) : ℝ))^8 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
  set s := ((2:ℝ) ^ (-(1/8) : ℝ))^k with hs
  have s0 : 0 < s := pow_pos r0 k
  have s8 : s^8 * (2:ℝ)^k = 1 := by rw [hs, ← pow_mul, mul_comm k 8, pow_mul, r8, ← mul_pow]; norm_num
  -- put `x = u/s`, then `u⁸ 2^k = x⁸` and `x ≤ 1 + x⁸`
  have e : u^8 * (2:ℝ)^k = (u/s)^8 := by rw [div_pow, eq_div_iff (by positivity), mul_assoc, mul_comm ((2:ℝ)^k), s8, mul_one]
  rw [e]
  set x := u/s with hx
  have x0 : 0 ≤ x := by positivity
  have ux : u = s * x := by rw [hx]; field_simp
  have : x ≤ 1 + x^8 := by
    rcases le_total x 1 with h | h
    · have : 0 ≤ x^8 := by positivity
      linarith
    · have : x^1 ≤ x^8 := pow_le_pow_right₀ h (by norm_num)
      rw [pow_one] at this; linarith
  calc u = s * x := ux
    _ ≤ _ := mul_le_mul_of_nonneg_left this s0.le
lemma e_le3 : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound (x := 1) (by simp) (n := 4) (by norm_num)
  have := (abs_le.1 h).2
  simp [Finset.sum_range_succ, Nat.factorial] at this; norm_num at this; linarith
lemma lg_le (q : ℝ) (k : ℕ) : (Real.log (2 + (2:ℝ)^k)) ^ q ≤ ((k:ℝ) + 2) ^ ⌈|q|⌉₊ := by
  have p1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have l1 : 1 ≤ Real.log (2 + (2:ℝ)^k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; have := e_le3; linarith
  have l2 : Real.log (2 + (2:ℝ)^k) ≤ k + 2 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h : (2:ℝ)^(k+2) ≤ Real.exp ((k:ℝ) + 2) := by
      have : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
      calc (2:ℝ)^(k+2) ≤ (Real.exp 1)^(k+2) := pow_le_pow_left₀ (by norm_num) this _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine le_trans ?_ h; rw [pow_add]; linarith
  calc _ ≤ (Real.log (2 + (2:ℝ)^k)) ^ ((⌈|q|⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le l1 ((le_abs_self q).trans (Nat.le_ceil _))
    _ = (Real.log (2 + (2:ℝ)^k)) ^ ⌈|q|⌉₊ := Real.rpow_natCast _ _
    _ ≤ _ := pow_le_pow_left₀ (by linarith) l2 _
/-- **second clause of Lemma H.11** -/
theorem h11_dyadic (q : ℝ) : ∃ (K : ℕ) (C : ℝ), ∀ u, 0 ≤ u → u ≤ 1/2 → ∀ M : ℕ,
    ∑ k ∈ Finset.range M, (((2:ℝ)^k)⁻¹ + u) * (1 + u^8 * (2:ℝ)^k)^(-(K:ℤ)) * (Real.log (2 + (2:ℝ)^k)) ^ q ≤ C := by
  set n := ⌈|q|⌉₊
  set r := (2:ℝ) ^ (-(1/8) : ℝ) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have r1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have rh : ∀ k : ℕ, ((2:ℝ)^k)⁻¹ ≤ r^k := fun k => by
    rw [← inv_pow]; refine pow_le_pow_left₀ (by norm_num) ?_ k
    rw [hr, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have S : Summable fun k : ℕ => 2 * (((k:ℝ) + 2)^n * r^k) := by
    have h := (summable_nat_add_iff 2).2 (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n (r := r) (by rw [Real.norm_of_nonneg r0.le]; exact r1))
    have := h.mul_left (2 * (r^2)⁻¹)
    refine this.congr fun k => ?_
    push_cast; rw [pow_add r]; field_simp
  refine ⟨1, ∑' k : ℕ, 2 * (((k:ℝ) + 2)^n * r^k), fun u hu _ M => ?_⟩
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (S.sum_le_tsum _ fun k _ => by positivity)
  have p0 : 0 < 1 + u^8 * (2:ℝ)^k := by positivity
  rw [Nat.cast_one, zpow_neg_one]
  have a : (((2:ℝ)^k)⁻¹ + u) * (1 + u^8 * (2:ℝ)^k)⁻¹ ≤ 2 * r^k := by
    have i1 : (1 + u^8 * (2:ℝ)^k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have : 0 ≤ u^8 * (2:ℝ)^k := by positivity
                                                                     linarith)
    have := mul_le_mul (rh k) i1 (by positivity) (by positivity)
    rw [mul_one] at this
    rw [add_mul]; linarith [u_le hu k]
  have l0 : 0 ≤ (Real.log (2 + (2:ℝ)^k)) ^ q := Real.rpow_nonneg (Real.log_nonneg (by have : (0:ℝ) < 2^k := by positivity
                                                                                      linarith)) _
  calc _ ≤ (2 * r^k) * ((k:ℝ) + 2)^n := mul_le_mul a (lg_le q k) l0 (by positivity)
    _ = _ := by ring
variable {L : ℕ} [NeZero L]
/-- one step from the annuli -/
lemma step_sum (F : Link L → ℝ) (hF : ∀ i, 0 ≤ F i) (r : Link L → ℕ) (hr : ∀ i, 1 ≤ r i) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) {S : ℝ} (hS : ∀ M, ∑ k ∈ Finset.range M, a k ≤ S)
    (h : ∀ k : ℕ, ∑ i, (if (2:ℝ)^k ≤ r i ∧ (r i : ℝ) < 2 * 2^k then F i else 0) ≤ (a k)^2) : ∑ i, F i ≤ S^2 := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, Nat.log 2 (r i) < M := ⟨(Finset.univ.sup fun i => Nat.log 2 (r i)) + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (f := fun i => Nat.log 2 (r i)) (Finset.mem_univ i))⟩
  have one : ∀ i, F i ≤ ∑ k ∈ Finset.range M, (if (2:ℝ)^k ≤ r i ∧ (r i : ℝ) < 2 * 2^k then F i else 0) := fun i => by
    have g := Finset.single_le_sum (f := fun k : ℕ => if (2:ℝ)^k ≤ r i ∧ (r i : ℝ) < 2 * 2^k then F i else 0) (fun k _ => by dsimp only; split_ifs; exacts [hF i, le_rfl]) (Finset.mem_range.2 (hM i))
    have c : (2:ℝ)^(Nat.log 2 (r i)) ≤ r i ∧ (r i : ℝ) < 2 * 2^(Nat.log 2 (r i)) := by
      constructor
      · exact_mod_cast Nat.pow_log_le_self 2 (by have := hr i; omega)
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (r i)
        rw [pow_succ'] at this; exact_mod_cast this
    dsimp only at g; rwa [if_pos c] at g
  calc ∑ i, F i ≤ ∑ i, ∑ k ∈ Finset.range M, _ := Finset.sum_le_sum fun i _ => one i
    _ = ∑ k ∈ Finset.range M, ∑ i, _ := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range M, (a k)^2 := Finset.sum_le_sum fun k _ => h k
    _ ≤ (∑ k ∈ Finset.range M, a k)^2 := Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => ha k
    _ ≤ S^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => ha k) (hS M) 2
/-- telescoping along `n` steps in one direction -/
lemma tele (f : Link L → HI.Site L → ℂ) {B : ℝ} (hB : ∀ x j, ∑ i, ‖f i x - f i (x + e1 L j)‖^2 ≤ B) (j : Bool) (x : HI.Site L) (n : ℕ) : ∑ i, ‖f i x - f i (x + n • e1 L j)‖^2 ≤ (n:ℝ)^2 * B := by
  have t : ∀ i, f i x - f i (x + n • e1 L j) = ∑ k ∈ Finset.range n, (f i (x + k • e1 L j) - f i (x + k • e1 L j + e1 L j)) := fun i => by
    have := Finset.sum_range_sub' (fun k => f i (x + k • e1 L j)) n
    rw [zero_smul, add_zero] at this; rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [succ_nsmul, add_assoc]
  calc ∑ i, ‖f i x - f i (x + n • e1 L j)‖^2 ≤ ∑ i, (n:ℝ) * ∑ k ∈ Finset.range n, ‖f i (x + k • e1 L j) - f i (x + k • e1 L j + e1 L j)‖^2 := Finset.sum_le_sum fun i _ => by
        rw [t i]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun k => ‖f i (x + k • e1 L j) - f i (x + k • e1 L j + e1 L j)‖)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using this
    _ = (n:ℝ) * ∑ k ∈ Finset.range n, ∑ i, ‖f i (x + k • e1 L j) - f i (x + k • e1 L j + e1 L j)‖^2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n:ℝ) * ∑ k ∈ Finset.range n, B := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hB _ j) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
lemma telz (f : Link L → HI.Site L → ℂ) {B : ℝ} (hB : ∀ x j, ∑ i, ‖f i x - f i (x + e1 L j)‖^2 ≤ B) (j : Bool) (x : HI.Site L) (z : ℤ) : ∑ i, ‖f i x - f i (x + z • e1 L j)‖^2 ≤ (z.natAbs:ℝ)^2 * B := by
  rcases Int.natAbs_eq z with h | h
  · have := tele f hB j x z.natAbs
    rw [h, natCast_zsmul]; simpa using this
  · have := tele f hB j (x + z • e1 L j) z.natAbs
    have e : x + z • e1 L j + z.natAbs • e1 L j = x := by rw [← natCast_zsmul, add_assoc, ← add_smul, show z + (z.natAbs : ℤ) = 0 by omega, zero_smul, add_zero]
    rw [e] at this
    simpa only [norm_sub_rev] using this
/-- **telescoping along a path**: one-step `ℓ²` bounds give the last clause of Lemma H.11 -/
theorem tele_path (f : Link L → HI.Site L → ℂ) {B : ℝ} (hB : ∀ x j, ∑ i, ‖f i x - f i (x + e1 L j)‖^2 ≤ B) (x y : HI.Site L) : ∑ i, ‖f i x - f i y‖^2 ≤ 4 * B * (dinf (x - y) : ℝ)^2 := by
  have B0 : 0 ≤ B := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hB 0 false)
  set z := x - y
  have ex : x = y + rep L z.1 • e1 L false + rep L z.2 • e1 L true := by
    have h1 := rep_cast z.1; have h2 := rep_cast z.2
    have : (rep L z.1 • e1 L false + rep L z.2 • e1 L true : HI.Site L) = z := by
      unfold e1; ext <;> simp [h1, h2]
    rw [add_assoc, this]; simp [z]
  set w := y + rep L z.1 • e1 L false
  have a := telz f hB false y (rep L z.1)
  have b := telz f hB true w (rep L z.2)
  rw [← ex] at b
  have d1 : ((rep L z.1).natAbs : ℝ)^2 ≤ (dinf z : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (le_max_left _ _)) 2
  have d2 : ((rep L z.2).natAbs : ℝ)^2 ≤ (dinf z : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (le_max_right _ _)) 2
  have c : ∀ i, ‖f i x - f i y‖^2 ≤ 2 * ‖f i y - f i w‖^2 + 2 * ‖f i w - f i x‖^2 := fun i => by
    have : ‖f i x - f i y‖ ≤ ‖f i y - f i w‖ + ‖f i w - f i x‖ := by rw [norm_sub_rev]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [norm_nonneg (f i x - f i y), sq_nonneg (‖f i y - f i w‖ - ‖f i w - f i x‖), norm_nonneg (f i y - f i w), norm_nonneg (f i w - f i x)]
  calc _ ≤ ∑ i, (2 * ‖f i y - f i w‖^2 + 2 * ‖f i w - f i x‖^2) := Finset.sum_le_sum fun i _ => c i
    _ = 2 * ∑ i, ‖f i y - f i w‖^2 + 2 * ∑ i, ‖f i w - f i x‖^2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ((dinf z : ℝ)^2 * B) + 2 * ((dinf z : ℝ)^2 * B) := by gcongr <;> [exact a.trans (mul_le_mul_of_nonneg_right d1 B0); exact b.trans (mul_le_mul_of_nonneg_right d2 B0)]
    _ = _ := by ring
end h11
/-- the annulus bound for neighbouring columns (third display of the first clause of `H_11`) -/
def H11col (ℓ : ℝ × ℝ → ℝ) : Prop := ∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : HI.Site L) (u : ℝ), PU p u →
    ∀ (x : HI.Site L) (j : Bool) (ϱ : ℝ), 1 ≤ ϱ →
      ∑ i : Link L, (if ϱ ≤ 1 + dinf (i.1 - x) ∧ (1 + dinf (i.1 - x) : ℝ) < 2 * ϱ then ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i (x + e1 L j)‖^2 else 0) ≤ (C * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2
/-- **last clause of Lemma H.11 from the annulus bound** -/
theorem h11_last {ℓ : ℝ × ℝ → ℝ} (h : H11col ℓ) : ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ x y : HI.Site L,
    ∑ i : Link L, ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i y‖^2 ≤ C * (dinf (x - y) : ℝ)^2 := by
  obtain ⟨K, S, hS⟩ := h11_dyadic 0
  obtain ⟨C, hC⟩ := h K
  refine ⟨4 * (|C| * S)^2, fun L nz ev p u hu x y => tele_path _ (fun x j => ?_) x y⟩
  have u0 : 0 ≤ u ∧ u ≤ 1/2 := by
    rcases hu with ⟨a, b, c⟩ | ⟨-, rfl⟩
    · have : 0 ≤ pinf p := le_max_of_le_left (abs_nonneg _)
      exact ⟨this.trans b, c⟩
    · norm_num
  refine step_sum _ (fun i => sq_nonneg _) (fun i => 1 + dinf (i.1 - x)) (fun i => Nat.le_add_right 1 _) (fun k => |C| * (((2:ℝ)^k)⁻¹ + u) * (1 + u^8 * (2:ℝ)^k)^(-(K:ℤ))) (fun k => by have := u0.1; positivity) (fun M => ?_) fun k => ?_
  · have := mul_le_mul_of_nonneg_left (hS u u0.1 u0.2 M) (abs_nonneg C)
    simp only [Real.rpow_zero, mul_one] at this
    rw [Finset.mul_sum] at this
    simpa only [mul_assoc] using this
  · have := hC L nz ev p u hu x j ((2:ℝ)^k) (one_le_pow₀ (by norm_num))
    push_cast
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
/-- **Lemma H.11 is reduced to its first clause** (the pointwise and annulus bounds, i.e. the summation by parts in the dyadic pieces) -/
theorem H_11_of {ℓ : ℝ × ℝ → ℝ} (h : (∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : HI.Site L) (u : ℝ), PU p u →
    (∀ (i : Link L) (x : HI.Site L), let r : ℝ := 1 + dinf (i.1 - x)
      ‖fgt ℓ (u^8) i x‖ ≤ C * r⁻¹ * (1 + u^8 * r)^(-(K:ℤ)) ∧
      ∀ j, ‖fgt ℓ (u^8) i (x + e1 L j) - fgt ℓ (u^8) i x‖ ≤ C * (r^2)⁻¹ * (1 + u^8 * r)^(-(K:ℤ))) ∧
    (∀ (x : HI.Site L) (j : Bool) (ϱ : ℝ), 1 ≤ ϱ →
      ∑ i : Link L, (if ϱ ≤ 1 + dinf (i.1 - x) ∧ (1 + dinf (i.1 - x) : ℝ) < 2 * ϱ then
        ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i (x + e1 L j)‖^2 else 0) ≤ (C * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2) ∧
    (∀ (i : Link L) (ϱ : ℝ), 1 ≤ ϱ →
      ∑ e : Link L, (if ϱ ≤ 1 + dinf (i.1 - e.1) ∧ (1 + dinf (i.1 - e.1) : ℝ) < 2 * ϱ then
        ‖fker ℓ (u^8) p i e.snd - fker ℓ (u^8) p i e.fst‖^2 else 0) ≤ (C * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2))) : H_11 ℓ :=
  ⟨h, h11_dyadic, h11_last fun K => let ⟨C, hC⟩ := h K; ⟨C, fun L nz ev p u hu => (hC L nz ev p u hu).2.1⟩⟩
end FH.HY
#print axioms FH.HY.chi_first
#print axioms FH.HY.chi_second
#print axioms FH.HY.h11_dyadic
#print axioms FH.HY.H_11_of
