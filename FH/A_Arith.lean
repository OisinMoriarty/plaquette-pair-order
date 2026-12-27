/-
FH.A_Arith: the numerical statements of Part A of the working text.md, proved outright.
Lines 239-268 (A.3-A.4 sizes), 322-326 (A.5 items 3, 4), 369-401 (A.8, A.9), 407-422 (A.10(3)), 430, 443-447.
Real powers `ε^s` with real `s`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace FH.A.Num

/-! ## The constants of A.3 -/
def g₀ : ℝ := 0.0180
def w : ℝ := 2.003
def s₁ : ℝ := 4 * w / (2 * g₀)
def a₂ : ℝ := 2 * (2 + 2) * s₁ * (4 * w)
def s₂ : ℝ := a₂ / g₀
def ρ : ℝ := 2520

/-- (A5) and "`‖W_e‖ ≤ w := 2.003`": `2(1+√2 r) ≤ 2.003` for `r ≤ 1/1000`. -/
theorem w_ok {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1/1000) : 2 * (1 + Real.sqrt 2 * r) ≤ w := by
  have : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold w; nlinarith

theorem s₁_lt : s₁ < 222.6 := by unfold s₁ w g₀; norm_num
/-- The text writes `a₂ := 2(2+2)s₁·4w < 14265`. This is true for `s₁ = 4w/(2g₀)`; the rounded bound
`s₁ < 222.6` alone gives only 14267.8. -/
theorem a₂_lt : a₂ < 14265 := by unfold a₂ s₁ w g₀; norm_num
theorem s₂_lt : s₂ < 7.93e5 := by unfold s₂ a₂ s₁ w g₀; norm_num

theorem s₁_pos : 0 < s₁ := by unfold s₁ w g₀; norm_num
theorem s₂_pos : 0 < s₂ := by unfold s₂ a₂ s₁ w g₀; norm_num

/-! ## The bound `v_d ≤ 0.06 (d+1) ρ^d` of Lemma A.4(2), from (A10) -/

/-- summand of the first sum of (A10) at `(k, l)` -/
def t1 (k l : ℕ) : ℝ := 4 * w * (2*s₁)^k * (2*s₂)^l / (k.factorial * l.factorial) *
  (∏ j ∈ Finset.range k, ((j:ℝ) + 4)) * ∏ i ∈ Finset.range l, ((k:ℝ) + 2*i + 5)
/-- second term of (A10), `d = 2l` -/
def t2 (l : ℕ) : ℝ := a₂ * (2*s₂)^(l-1) / l.factorial * ∏ i ∈ Finset.range (l-1), (2*(i:ℝ) + 6)
/-- `v_d` of (A10); products over `j = 1..k` are shifted to start at 0 -/
def v (d : ℕ) : ℝ := (∑ p ∈ (Finset.range d ×ˢ Finset.range d).filter (fun p => p.1 + 2*p.2 + 1 = d), t1 p.1 p.2)
  + if d % 2 = 0 ∧ 4 ≤ d then t2 (d/2) else 0

theorem prod1 (k : ℕ) : (∏ j ∈ Finset.range k, ((j:ℝ) + 4)) ≤ k.factorial * 2^(k+3) := by
  have h : ∏ j ∈ Finset.range k, (j + 4) = (3+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_prod_range]; exact Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ j ∈ Finset.range k, (j + 4) ≤ k.factorial * 2^(k+3) := by
    rw [h, Nat.ascFactorial_eq_factorial_mul_choose]
    refine Nat.mul_le_mul_left _ ?_
    rw [add_comm 3 k]; exact Nat.choose_le_two_pow _ _
  exact_mod_cast h2

theorem prod2 (k l : ℕ) : (∏ i ∈ Finset.range l, ((k:ℝ) + 2*i + 5)) ≤ l.factorial * 4^l * 2^((k+4)/2) := by
  set k' := (k+4)/2 with hk
  have h : ∏ i ∈ Finset.range l, (k + 2*i + 5) ≤ 2^l * (k'+1).ascFactorial l := by
    rw [Nat.ascFactorial_eq_prod_range, ← Finset.card_range l, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => by omega
  have h2 : ∏ i ∈ Finset.range l, (k + 2*i + 5) ≤ l.factorial * 4^l * 2^k' := by
    refine h.trans ?_
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    have := Nat.choose_le_two_pow (k'+l) l
    calc 2^l * (l.factorial * (k'+l).choose l) ≤ 2^l * (l.factorial * 2^(k'+l)) := by gcongr
      _ = l.factorial * 4^l * 2^k' := by rw [show (4:ℕ) = 2*2 by norm_num, mul_pow, pow_add]; ring
  exact_mod_cast h2

theorem half_pow (k : ℕ) : (2:ℝ)^((k+4)/2) ≤ 4 * (1.41422)^k := by
  have h1 : ((2:ℝ)^((k+4)/2))^2 ≤ (4 * (1.41422)^k)^2 := by
    rw [← pow_mul]
    calc (2:ℝ)^((k+4)/2*2) ≤ 2^(k+4) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 16 * 2^k := by ring
      _ ≤ 16 * (1.41422^2)^k := by gcongr; norm_num
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]; norm_num
  exact le_of_sq_le_sq h1 (by positivity)

theorem t1_le (k l : ℕ) : t1 k l ≤ 128 * w * (1260:ℝ)^k * (ρ^2)^l := by
  have hf1 : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hf2 : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have hs := s₁_pos; have hs2 := s₂_pos
  have hw : 0 < w := by unfold w; norm_num
  have p0 : 0 ≤ ∏ j ∈ Finset.range k, ((j:ℝ) + 4) := Finset.prod_nonneg fun _ _ => by positivity
  have p0' : 0 ≤ ∏ i ∈ Finset.range l, ((k:ℝ) + 2*i + 5) := Finset.prod_nonneg fun _ _ => by positivity
  unfold t1
  calc _ ≤ 4 * w * (2*s₁)^k * (2*s₂)^l / (k.factorial * l.factorial) * (k.factorial * 2^(k+3)) *
        (l.factorial * 4^l * (4 * (1.41422)^k)) := by
        have := (prod2 k l).trans (mul_le_mul_of_nonneg_left (half_pow k) (by positivity))
        have := prod1 k
        gcongr
    _ = 128 * w * (2*s₁*2*1.41422)^k * (2*s₂*4)^l := by
        rw [mul_pow (2*s₁*2), mul_pow (2*s₁), mul_pow (2*s₂) 4, pow_add]; field_simp; ring
    _ ≤ _ := by
        have h1 : 2*s₁*2*1.41422 ≤ 1260 := by unfold s₁ w g₀; norm_num
        have h2 : 2*s₂*4 ≤ ρ^2 := by unfold s₂ a₂ s₁ w g₀ ρ; norm_num
        gcongr

theorem t2_le {l : ℕ} (hl : 1 ≤ l) : t2 l ≤ g₀ * (ρ^2)^l := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l-1, by omega⟩
  have hp : (∏ i ∈ Finset.range m, (2*(i:ℝ) + 6)) = 2^m * ((m+2).factorial : ℝ) / 2 := by
    induction m with
    | zero => norm_num [Nat.factorial]
    | succ m ih => rw [Finset.prod_range_succ, ih (by omega), Nat.factorial_succ (m+2)]; push_cast; ring
  unfold t2
  rw [Nat.add_sub_cancel, hp, Nat.factorial_succ (m+1)]
  have hf : (0:ℝ) < (m+1).factorial := by exact_mod_cast (m+1).factorial_pos
  have hs := s₂_pos
  have e1 : a₂ = g₀ * s₂ := by unfold s₂; rw [mul_div_cancel₀]; unfold g₀; norm_num
  have h2 : ((m:ℝ) + 2) ≤ 2 * 2^m := by
    have : m + 1 ≤ 2^m := Nat.lt_two_pow_self
    have : ((m:ℝ) + 1) ≤ 2^m := by exact_mod_cast this
    have : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    linarith
  have hg : 0 < g₀ := by unfold g₀; norm_num
  calc _ = g₀ * s₂ * (4*s₂)^m * ((m:ℝ)+2) / 2 := by
        rw [e1, show (4*s₂) = 2*s₂*2 by ring, mul_pow (2*s₂) 2]; push_cast; field_simp; ring
    _ ≤ g₀ * s₂ * (4*s₂)^m * (2*2^m) / 2 := by gcongr
    _ = g₀ * (s₂ * (8*s₂)^m) := by rw [show 8*s₂ = 4*s₂*2 by ring, mul_pow (4*s₂) 2]; ring
    _ ≤ g₀ * (ρ^2 * (ρ^2)^m) := by
        have h1 : s₂ ≤ ρ^2 := by unfold s₂ a₂ s₁ w g₀ ρ; norm_num
        have h3 : 8*s₂ ≤ ρ^2 := by unfold s₂ a₂ s₁ w g₀ ρ; norm_num
        gcongr
    _ = _ := by ring

/-- **The norm bound of Lemma A.4(2).** -/
theorem v_le {d : ℕ} (hd : 3 ≤ d) : v d ≤ 0.06 * (d+1) * ρ^d := by
  have hw : 0 < w := by unfold w; norm_num
  have hρ : 0 < ρ := by unfold ρ; norm_num
  have hterm : ∀ p ∈ (Finset.range d ×ˢ Finset.range d).filter (fun p : ℕ × ℕ => p.1 + 2*p.2 + 1 = d),
      t1 p.1 p.2 ≤ 128 * w * ρ^d / ρ := by
    intro p hp
    have e : p.1 + 2*p.2 + 1 = d := (Finset.mem_filter.1 hp).2
    refine (t1_le _ _).trans ?_
    have e2 : ρ^d = ρ^p.1 * (ρ^2)^p.2 * ρ := by rw [← pow_mul, ← pow_add, ← pow_succ, e]
    rw [e2, le_div_iff₀ hρ]
    have : (1260:ℝ)^p.1 ≤ ρ^p.1 := by gcongr; unfold ρ; norm_num
    calc _ ≤ 128 * w * ρ^p.1 * (ρ^2)^p.2 * ρ := by gcongr
      _ = _ := by ring
  have hcard : (((Finset.range d ×ˢ Finset.range d).filter (fun p : ℕ × ℕ => p.1 + 2*p.2 + 1 = d)).card : ℝ)
      ≤ (d+1)/2 := by
    have : ((Finset.range d ×ˢ Finset.range d).filter (fun p : ℕ × ℕ => p.1 + 2*p.2 + 1 = d)).card
        ≤ (Finset.range ((d+1)/2)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
      · have := (Finset.mem_filter.1 hp).2; simp only [Finset.coe_range, Set.mem_Iio]; omega
      · have h1 := (Finset.mem_filter.1 hp).2; have h2 := (Finset.mem_filter.1 hq).2
        simp only at h; ext; · omega
        exact h
    rw [Finset.card_range] at this
    calc _ ≤ (((d+1)/2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := by have := Nat.cast_div_le (m := d+1) (n := 2) (α := ℝ); push_cast at this; exact this
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have h2 : (if d % 2 = 0 ∧ 4 ≤ d then t2 (d/2) else 0) ≤ g₀ * ρ^d := by
    split_ifs with h
    · have := t2_le (l := d/2) (by omega)
      rwa [← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)] at this
    · unfold g₀; positivity
  unfold v
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hpow : 0 < ρ^d := by positivity
  calc _ ≤ ((d+1)/2 : ℝ) * (128 * w * ρ^d / ρ) + g₀ * ρ^d := by
        refine add_le_add (hsum.trans ?_) h2
        gcongr
    _ = (64 * w / ρ * (d+1) + g₀) * ρ^d := by field_simp; ring
    _ ≤ _ := by
        gcongr
        unfold w ρ g₀; nlinarith

/-! ## A.5 items 3 and 4, for `a_* > 4.13162·10⁻⁵` -/
theorem D₁_ok {as : ℝ} (h : 4.13162e-5 < as) : 2 * (4 * w) / as < 4e5 := by
  rw [div_lt_iff₀ (by linarith)]; unfold w; nlinarith
theorem D₂_ok {as : ℝ} (h : 4.13162e-5 < as) : 2 * (a₂ + 4 * 0.0366) / as + 2*4*(1/2) + 4*2 < 7e8 := by
  have : 2 * (a₂ + 4 * 0.0366) / as < 6.95e8 := by
    rw [div_lt_iff₀ (by linarith)]; have := a₂_lt; nlinarith
  linarith
/-- `2 v_d ε^{d-2}/a_* ≤ C_V^d ε^{d-2}` with `C_V = 6·10⁴`. -/
theorem CV_ok {as : ℝ} (h : 4.13162e-5 < as) {d : ℕ} (hd : 3 ≤ d) : 2 * v d / as ≤ (6e4:ℝ)^d := by
  rw [div_le_iff₀ (by linarith)]
  have h1 := v_le hd
  have h2 : 2905 * ((d:ℝ)+1) * ρ^d ≤ 6e4^d := by
    induction d, hd using Nat.le_induction with
    | base => unfold ρ; norm_num
    | succ n hn ih =>
      have ih := ih (v_le hn)
      have : (3:ℝ) ≤ n := by exact_mod_cast hn
      have p : 0 < ρ^n := by unfold ρ; positivity
      calc 2905 * (((n+1:ℕ):ℝ)+1) * ρ^(n+1) = (2905 * ((n:ℝ)+2) * ρ^n) * ρ := by push_cast; ring
        _ ≤ (2905 * (2 * ((n:ℝ)+1)) * ρ^n) * 3e4 := by unfold ρ; gcongr <;> linarith
        _ = (2905 * ((n:ℝ)+1) * ρ^n) * 6e4 := by ring
        _ ≤ 6e4^n * 6e4 := by gcongr
        _ = _ := by ring
  have p : 0 < ρ^d := by unfold ρ; positivity
  have p2 : (0:ℝ) < 6e4^d := by positivity
  nlinarith

/-! ## Lemma A.8: the conditions (A21) -/
def α : ℝ := 1/100
def Dc1 : ℝ := 4e5
def Dc2 : ℝ := 7e8
def CV : ℝ := 6e4
def Cc2 : ℝ := 5e26

/-- (A21)(i)-(iv), `λ = log(1/ε)`, `t = ε²`. -/
structure A21 (g τ ε : ℝ) : Prop where
  i : 3 * α * Real.log (1/ε) / τ ≤ g / (4 * ε^2)
  ii : 2^20 * Dc1 * ε ^ (-1 - 7*α) + 2^30 * Dc2 * ε ^ (-14*α) ≤ g / (2 * ε^2)
  iii : 2^10 * CV * ε ^ (1 - 7*α) ≤ 1/2
  iv : 16 * Real.log 2 + Cc2 * τ * ε ^ (1 - 21*α) ≤ α * Real.log (1/ε)

/-- "`Cc2 = 5·10²⁶`": `2·2¹⁰(2¹⁰C_V)³ ≤ Cc2`. -/
theorem C₂_ok : 2 * 2^10 * (2^10 * CV)^3 ≤ Cc2 := by unfold CV Cc2; norm_num

/-- (iv) forces `ε < 2^{-1600}` (line 443). -/
theorem forced {g τ ε : ℝ} (hτ : 0 < τ) (h0 : 0 < ε) (h : A21 g τ ε) : ε < 2^(-1600 : ℤ) := by
  have h1 := h.iv
  have h2 : 0 < Cc2 * τ * ε ^ (1 - 21*α) := by unfold Cc2; positivity
  have h3 : 1600 * Real.log 2 < Real.log (1/ε) := by unfold α at h1 h2; linarith
  have h4 : Real.log ((2:ℝ)^(1600:ℕ)) < Real.log (1/ε) := by rw [Real.log_pow]; exact_mod_cast h3
  have h5 := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h4
  rw [lt_div_iff₀ h0] at h5
  rw [zpow_neg, lt_inv_comm₀ h0 (by positivity)]
  rw [← one_div, lt_div_iff₀ h0]; exact_mod_cast h5

set_option exponentiation.threshold 2000 in
/-- **Last sentence of Lemma A.8**: for `10⁻¹⁰⁰ ≤ τ ≤ 10¹⁰⁰`, all four conditions hold for all `0 < ε ≤ 10⁻⁴⁸²`. -/
theorem A21_ok {g τ ε : ℝ} (hg : 435 ≤ g) (h1 : (10:ℝ)^(-100:ℤ) ≤ τ) (h2 : τ ≤ 10^(100:ℕ)) (h0 : 0 < ε)
    (h : ε ≤ (10:ℝ)^(-482:ℤ)) : A21 g τ ε := by
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) h1
  have pw : ∀ s : ℝ, 0 ≤ s → ε ^ s ≤ (10:ℝ) ^ (-482 * s) := by
    intro s hs
    calc ε ^ s ≤ ((10:ℝ)^(-482:ℤ)) ^ s := Real.rpow_le_rpow h0.le h hs
      _ = _ := by rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have pw' : ∀ (s : ℝ) (n : ℕ), (n:ℝ) ≤ 482 * s → 0 ≤ s → ε ^ s ≤ 1 / 10^n := by
    intro s n hn hs
    refine (pw s hs).trans ?_
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 : 0 < ε^2 := by positivity
  constructor
  · have hl : Real.log (1/ε) ≤ 1/ε := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [div_le_iff₀ hτ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : Real.log (1/ε) * ε^2 ≤ ε := by
      calc _ ≤ 1/ε * ε^2 := by gcongr
        _ = ε := by field_simp
    have h4 : ε ≤ (10:ℝ)^(-100:ℤ) := h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    unfold α; nlinarith
  · have a1 : ε ^ (-1 - 7*α) = ε ^ (0.93:ℝ) / ε^2 := by
      rw [eq_div_iff e2.ne', ← Real.rpow_natCast ε 2, ← Real.rpow_add h0]; congr 1; unfold α; norm_num
    have a2 : ε ^ (-14*α) = ε ^ (1.86:ℝ) / ε^2 := by
      rw [eq_div_iff e2.ne', ← Real.rpow_natCast ε 2, ← Real.rpow_add h0]; congr 1; unfold α; norm_num
    have b1 := pw' 0.93 20 (by norm_num) (by norm_num)
    have b2 := pw' 1.86 20 (by norm_num) (by norm_num)
    rw [a1, a2, show 2^20 * Dc1 * (ε ^ (0.93:ℝ) / ε^2) + 2^30 * Dc2 * (ε ^ (1.86:ℝ) / ε^2)
      = (2^20 * Dc1 * ε ^ (0.93:ℝ) + 2^30 * Dc2 * ε ^ (1.86:ℝ)) / ε^2 by ring, div_le_div_iff₀ e2 (by positivity)]
    have : 2^20 * Dc1 * ε ^ (0.93:ℝ) + 2^30 * Dc2 * ε ^ (1.86:ℝ) ≤ 1 := by
      unfold Dc1 Dc2
      calc _ ≤ 2^20 * 4e5 * (1/10^20) + 2^30 * 7e8 * (1/10^20 : ℝ) := by gcongr
        _ ≤ 1 := by norm_num
    nlinarith
  · have b := pw' (1 - 7*α) 20 (by unfold α; norm_num) (by unfold α; norm_num)
    unfold CV
    calc _ ≤ 2^10 * 6e4 * (1/10^20 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have b := pw' (1 - 21*α) 130 (by unfold α; norm_num) (by unfold α; norm_num)
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ)); linarith
    have big : 1601 * Real.log 2 ≤ Real.log (1/ε) := by
      have : (1601:ℕ) * Real.log 2 = Real.log ((2:ℝ)^(1601:ℕ)) := by rw [Real.log_pow]
      rw [show (1601:ℝ) = ((1601:ℕ):ℝ) by norm_num, this]
      refine Real.log_le_log (by positivity) ?_
      rw [le_div_iff₀ h0]
      calc (2:ℝ)^(1601:ℕ) * ε ≤ 2^(1601:ℕ) * (10:ℝ)^(-482:ℤ) := by gcongr
        _ ≤ 1 := by
          rw [zpow_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact_mod_cast (by norm_num : (2:ℕ)^1601 ≤ 10^482)
    have small : Cc2 * τ * ε ^ (1 - 21*α) ≤ 1/1000 := by
      unfold Cc2
      calc _ ≤ 5e26 * 10^(100:ℕ) * (1/10^130 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    unfold α at *; linarith

/-! ## Lemma A.9, A.10(3), A.11(2) -/

/-- **Lemma A.9**, the exponent: under (A26) the exponent of (A25) with the extra factors is at most that of (A22).
`n = |Z|`, `dt = d_tot`, `Tf = T_f`, `k = ⌈C_*(d_tot + T_f/τ)⌉ + |Z|`, `gt = g/t`. -/
theorem A_9_exponent {al lam κ Cs c₁ c₂ gt τ Tf : ℝ} {n dt : ℕ} (hn : 1 ≤ n) (hκ : 0 < κ) (hT : 0 ≤ Tf)
    (h1 : 2*κ ≤ al*lam) (h2 : κ*Cs + c₁ ≤ al*lam) (h3 : κ*Cs/τ + c₂ ≤ 3*gt/16) :
    κ * ((⌈Cs * (dt + Tf/τ)⌉ : ℝ) + n) + gt*Tf/16 + c₁*dt + c₂*Tf ≤ al*lam*(n + dt) + gt*Tf/4 := by
  have hc := (Int.ceil_lt_add_one (Cs * (dt + Tf/τ))).le
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a1 : κ * ((⌈Cs * (dt + Tf/τ)⌉ : ℝ) + n) ≤ κ*Cs*dt + κ*Cs/τ*Tf + 2*κ*n := by
    have e : κ*Cs*dt + κ*Cs/τ*Tf = κ * (Cs * (dt + Tf/τ)) := by ring
    rw [e]; nlinarith
  have a2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) dt)
  have a3 := mul_le_mul_of_nonneg_right h3 hT
  have a4 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

/-- **Lemma A.10(3)**, the sum: `2 Σ_{m≥1} 36^{m-1} q^m ≤ 1` if `q = e^{λ₀-αλ} ≤ 1/38`, i.e. (A28). -/
theorem A_10_sum {lam0 al : ℝ} (h : lam0 + Real.log 38 ≤ al) :
    HasSum (fun m : ℕ => 2 * (36:ℝ)^m * Real.exp (lam0 - al)^(m+1))
      (2 * Real.exp (lam0 - al) / (1 - 36 * Real.exp (lam0 - al))) ∧
    2 * Real.exp (lam0 - al) / (1 - 36 * Real.exp (lam0 - al)) ≤ 1 := by
  set q := Real.exp (lam0 - al)
  have hq0 : 0 < q := Real.exp_pos _
  have hq : q ≤ 1/38 := by
    have : q ≤ Real.exp (-Real.log 38) := Real.exp_le_exp.2 (by linarith)
    rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at this
  refine ⟨?_, by rw [div_le_one (by linarith)]; linarith⟩
  have := (hasSum_geometric_of_lt_one (r := 36*q) (by positivity) (by linarith)).mul_left (2*q)
  convert this using 1
  ext m; rw [mul_pow]; ring

/-- **A.11(2)**: `8 u_* T = g T/(16 t)` for `u_* = g/(128 t)`. -/
theorem A_11_reserve (g t T : ℝ) (ht : 0 < t) : 8 * (g/(128*t)) * T = g*T/(16*t) := by field_simp; ring

/-- (A29) implies `log(1/ε) ≥ 100 exp(2ν_t Λ²)` when `λ₀ ≥ 1 + R₀^ν`, `R₀ ≥ e^{2Λ²}` (line 447). -/
theorem doubly {lam0 lε R₀ Λ ν : ℝ} (hν : 0 ≤ ν) (h : 100 * (lam0 + Real.log 38) ≤ lε) (h1 : 1 + R₀^ν ≤ lam0)
    (h2 : Real.exp (2*Λ^2) ≤ R₀) : 100 * Real.exp (2*ν*Λ^2) ≤ lε := by
  have h3 : Real.exp (2*ν*Λ^2) ≤ R₀^ν := by
    calc _ = Real.exp (2*Λ^2)^ν := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le h2 hν
  have := Real.log_nonneg (show (1:ℝ) ≤ 38 by norm_num)
  linarith

#print axioms v_le
#print axioms CV_ok
#print axioms A21_ok
#print axioms forced
#print axioms A_9_exponent
#print axioms A_10_sum
end FH.A.Num
