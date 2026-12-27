/-
FH.HX_I9: Lemma I.9 (scalar bound for the disk) proved: `I_9_proof : I_9`.  162 terms are summed exactly (integers of mesh 2^-60, checked by the
kernel, no `native_decide`); the rest is bounded with `u_k²(2k+1) ↓`, sharper than the tail bound of the text, so K = 65536 is not needed.
-/
import FH.HX_Scal

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## integer brackets of `u_k` -/
def SS : ℕ := 2^60
def ua (k : ℕ) : ℕ := Nat.rec SS (fun k a => a * (2*k+1) / (2*k+2) + 1) k
def la (k : ℕ) : ℕ := Nat.rec SS (fun k a => a * (2*k+1) / (2*k+2)) k
lemma ua_ge (k : ℕ) : SS * uu k ≤ ua k := by
  induction k with
  | zero => simp [uu, ua]
  | succ k ih =>
    have h : (ua (k+1) : ℝ) = ((ua k * (2*k+1) / (2*k+2) : ℕ) : ℝ) + 1 := by show ((ua k * (2*k+1) / (2*k+2) + 1 : ℕ) : ℝ) = _; push_cast; ring
    have h2 := Nat.lt_div_mul_add (a := ua k * (2*k+1)) (b := 2*k+2) (by omega)
    have h3 : (ua k : ℝ) * (2*k+1) < ((ua k * (2*k+1) / (2*k+2) : ℕ) : ℝ) * (2*k+2) + (2*k+2) := by exact_mod_cast h2
    have p : (0:ℝ) < 2*k+2 := by positivity
    rw [h, uu_succ, ← mul_assoc, mul_div_assoc', div_le_iff₀ p]
    have := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 2*k+1 by positivity); nlinarith
lemma la_le (k : ℕ) : (la k : ℝ) ≤ SS * uu k := by
  induction k with
  | zero => simp [uu, la]
  | succ k ih =>
    have h : (la (k+1) : ℝ) = ((la k * (2*k+1) / (2*k+2) : ℕ) : ℝ) := rfl
    have h2 := Nat.div_mul_le_self (la k * (2*k+1)) (2*k+2)
    have h3 : ((la k * (2*k+1) / (2*k+2) : ℕ) : ℝ) * (2*k+2) ≤ (la k : ℝ) * (2*k+1) := by exact_mod_cast h2
    have p : (0:ℝ) < 2*k+2 := by positivity
    rw [h, uu_succ, ← mul_assoc, mul_div_assoc', le_div_iff₀ p]
    have := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 2*k+1 by positivity); linarith
/-- kernel-friendly sum -/
def sN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n
lemma sN_eq (f : ℕ → ℕ) (n : ℕ) : sN f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
lemma SSpos : (0:ℝ) < SS := by unfold SS; positivity

/-! ## tail -/
lemma w_anti {K0 : ℕ} {ω : ℝ} (h : uu K0 ^ 2 * (2*K0+1) ≤ ω^2) {k : ℕ} (hk : K0 ≤ k) : uu k ^ 2 * (2*k+1) ≤ ω^2 := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    refine le_trans ?_ ih
    rw [uu_succ, mul_pow, mul_assoc]; push_cast; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
lemma cube_step {k : ℕ} (hk : 1 ≤ k) {ω : ℝ} (hω : 0 ≤ ω) (h : uu k ^ 2 * (2*k+1) ≤ ω^2) :
    uu k ^ 3 ≤ ω^3 * (1 / Real.sqrt (2*k) - 1 / Real.sqrt (2*k+2)) := by
  have k0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set p := Real.sqrt (2*k); set r := Real.sqrt (2*k+2); set q := Real.sqrt (2*k+1)
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have p2 : p^2 = 2*k := Real.sq_sqrt (by positivity)
  have r2 : r^2 = 2*k+2 := Real.sq_sqrt (by positivity)
  have q2 : q^2 = 2*k+1 := Real.sq_sqrt (by positivity)
  have hu0 := uu_pos k
  have h1 : uu k * q ≤ ω := by
    refine (abs_le_of_sq_le_sq' (a := uu k * q) (b := ω) ?_ hω).2
    rw [mul_pow, q2]; exact h
  have h2 : p * r ≤ q^2 := by nlinarith [sq_nonneg (p - r)]
  have h3 : p + r ≤ 2 * q := by nlinarith [sq_nonneg (p - r)]
  have e : 1 / p - 1 / r = 2 / (p * r * (p + r)) := by
    have : (r - p) * (p + r) = 2 := by nlinarith
    field_simp; linarith
  rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
  have h4 : p * r * (p + r) ≤ q^2 * (2 * q) := mul_le_mul h2 h3 (by positivity) (by positivity)
  calc uu k ^ 3 * (p * r * (p + r)) ≤ uu k ^ 3 * (q^2 * (2 * q)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (uu k * q)^3 * 2 := by ring
    _ ≤ ω^3 * 2 := by have := pow_le_pow_left₀ (by positivity : 0 ≤ uu k * q) h1 3; linarith
lemma cube_tail {K0 : ℕ} {ω : ℝ} (hω : 0 ≤ ω) (h : uu K0 ^ 2 * (2*K0+1) ≤ ω^2) {n : ℕ} (hn : K0 ≤ n) :
    ∑ k ∈ Finset.Ico (K0+1) (n+1), uu k ^ 3 ≤ ω^3 * (1 / Real.sqrt (2*K0+2) - 1 / Real.sqrt (2*n+2)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have := cube_step (k := n+1) (by omega) hω (w_anti h (by omega)); push_cast at this ⊢
    rw [show 2 * ((n:ℝ)+1) = 2*n+2 by ring] at this ⊢; linarith

/-! ## the sum for I.9 -/
def fp (k : ℕ) : ℕ := ua k * (49 * ua k ^ 2 + 85 * ua (k+1) ^ 2)
def fm (k : ℕ) : ℕ := la k * (5 * la (k+2) ^ 2 + la (k+3) ^ 2)
set_option maxRecDepth 100000 in
lemma num9 : sN fp 162 * 10000 ≤ 8532 * 128 * SS^3 + 10000 * sN fm 162 := by decide +kernel
set_option maxRecDepth 100000 in
lemma num9' : ua 161 ^ 2 * 323 * 10000^2 ≤ 7991^2 * SS^2 := by decide +kernel
/-- even coefficients of `128 P (1+γ)` -/
def e9 (k : ℕ) : ℝ := (49 * uu k ^ 2 + 85 * uu (k+1) ^ 2 - 5 * uu (k+2) ^ 2 - uu (k+3) ^ 2) / 128
lemma om9 : uu 161 ^ 2 * (2*(161:ℕ)+1) ≤ (0.7991:ℝ)^2 := by
  have h : (ua 161 : ℝ)^2 * 323 * 10000^2 ≤ 7991^2 * (SS:ℝ)^2 := by exact_mod_cast num9'
  have h1 : (SS * uu 161)^2 ≤ (ua 161 : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg SSpos.le (uu_pos _).le) (ua_ge 161) 2
  have h2 := SSpos
  have : (SS:ℝ)^2 * (uu 161 ^ 2 * 323 * 10000^2) ≤ (SS:ℝ)^2 * 7991^2 := by nlinarith
  have := le_of_mul_le_mul_left this (by positivity)
  push_cast; linarith
lemma sum9a : ∑ k ∈ Finset.range 162, uu k * e9 k ≤ 0.8532 := by
  have h : ((sN fp 162 : ℕ) : ℝ) * 10000 ≤ 8532 * 128 * (SS:ℝ)^3 + 10000 * (sN fm 162 : ℕ) := by exact_mod_cast num9
  rw [sN_eq, sN_eq] at h; push_cast at h
  have pt : ∀ k, (SS:ℝ)^3 * (128 * (uu k * e9 k)) ≤ (fp k : ℝ) - fm k := by
    intro k
    have p1 : (SS * uu k) * (49 * (SS * uu k)^2 + 85 * (SS * uu (k+1))^2) ≤ (fp k : ℝ) := by
      unfold fp; push_cast
      have := ua_ge k; have := ua_ge (k+1); have := uu_pos k; have := uu_pos (k+1); have := SSpos
      gcongr
    have p2 : (fm k : ℝ) ≤ (SS * uu k) * (5 * (SS * uu (k+2))^2 + (SS * uu (k+3))^2) := by
      unfold fm; push_cast
      have := la_le k; have := la_le (k+2); have := la_le (k+3)
      have : 0 ≤ (SS:ℝ) * uu k := mul_nonneg SSpos.le (uu_pos k).le
      gcongr
    unfold e9; nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range 162) => pt k
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at this
  have h3 : (SS:ℝ)^3 * (128 * ∑ k ∈ Finset.range 162, uu k * e9 k) ≤ (SS:ℝ)^3 * (128 * 0.8532) := by linarith
  have := le_of_mul_le_mul_left h3 (pow_pos SSpos 3); linarith
lemma e9_le (k : ℕ) : uu k * e9 k ≤ 134/128 * uu k ^ 3 := by
  have h1 := uu_le k; have h0 := uu_pos k; have h2 := uu_pos (k+1)
  have : e9 k ≤ 134/128 * uu k ^ 2 := by unfold e9; nlinarith [sq_nonneg (uu (k+2)), sq_nonneg (uu (k+3))]
  calc _ ≤ uu k * (134/128 * uu k ^ 2) := mul_le_mul_of_nonneg_left this h0.le
    _ = _ := by ring
lemma sum9 {K : ℕ} (hK : 161 ≤ K) : ∑ k ∈ Finset.range (K+1), uu k * e9 k ≤ 0.8532 + 134/128 * (0.7991^3 / 18) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 162) (by omega), ← Finset.range_eq_Ico]
  have h2 := cube_tail (K0 := 161) (by norm_num) om9 hK
  have h3 : ∑ k ∈ Finset.Ico 162 (K+1), uu k * e9 k ≤ 134/128 * ∑ k ∈ Finset.Ico (161+1) (K+1), uu k ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => e9_le k
  have s18 : Real.sqrt (2*(161:ℕ)+2) = 18 := by rw [show (2*((161:ℕ):ℝ)+2) = 18^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [s18] at h2
  have : 0 ≤ 1 / Real.sqrt (2*(K:ℝ)+2) := by positivity
  have := sum9a
  have h5 : (0.7991:ℝ)^3 * (1/18 - 1 / Real.sqrt (2*(K:ℝ)+2)) ≤ 0.7991^3 / 18 := by nlinarith
  linarith

theorem I_9_proof : I_9 := by
  intro L nz hE hL s h0 h1
  have g1 : ∀ q : Site L, gam q ≤ 1 := gam_le
  have g2 : ∀ q : Site L, -1 ≤ gam q := neg_gam_le
  have pos : ∀ q : Site L, 0 ≤ 1 + s * gam q := fun q => by nlinarith [g2 q]
  have G0 : ∀ q : Site L, 0 ≤ G9 q ∧ G9 q ≤ 1 := fun q => ⟨le_max_right _ _, max_le (by linarith [g1 q]) zero_le_one⟩
  have GP : ∀ q : Site L, G9 q ≤ (49 + 75 * gam q + 10 * gam q^2 - 10 * gam q^3 + 5 * gam q^4 - gam q^5) / 128 := by
    intro q
    refine max_le ?_ ?_
    · have : 0 ≤ (1 - gam q)^5 := pow_nonneg (by linarith [g1 q]) 5; nlinarith
    · set w := (1 - gam q)/2 with hw
      have hw0 : 0 ≤ w := by rw [hw]; linarith [g1 q]
      have e : gam q = 1 - 2 * w := by rw [hw]; ring
      have : 0 ≤ (w-1)^2 * (w^3 + 2*w^2 + 3*w + 4) := by positivity
      rw [e]; nlinarith
  have key := scal_split (L := L) hE (G := G9) (s := s) (gm := 2) (A := 0.8532 + 134/128 * (0.7991^3 / 18)) (K := 10^10) (by norm_num)
    (fun q => mul_nonneg (G0 q).1 (pos q)) (fun q => by nlinarith [G0 q, pos q, g1 q, mul_le_mul_of_nonneg_left (g1 q) h0]) ?_
  · refine key.trans ?_
    have : Real.sqrt ((10^10 : ℕ) : ℝ) = 10^5 := by rw [show (((10^10 : ℕ)) : ℝ) = (10^5)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [this]; norm_num
  · refine (Finset.sum_le_sum (g := fun k => uu k * e9 k) fun k hk => ?_).trans (sum9 (by norm_num))
    refine mul_le_mul_of_nonneg_left ?_ (uu_pos k).le
    have hk' : k ≤ 10^10 := by have := Finset.mem_range.mp hk; omega
    have ev2 : ∀ q : Site L, 0 ≤ gam q ^ (2*k) := fun q => (even_two_mul k).pow_nonneg _
    have m0 := av_pow (L := L) (m := 2*k) (by omega)
    have m1 := av_pow (L := L) (m := 2*k+1) (by omega)
    have m2 := av_pow (L := L) (m := 2*(k+1)) (by omega)
    have m3 := av_pow (L := L) (m := 2*(k+1)+1) (by omega)
    have m4 := av_pow (L := L) (m := 2*(k+2)) (by omega)
    have m5 := av_pow (L := L) (m := 2*(k+2)+1) (by omega)
    have m6 := av_pow (L := L) (m := 2*(k+3)) (by omega)
    rw [if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num)] at m0 m2 m4 m6
    rw [if_neg (by omega)] at m1 m3 m5
    calc av (fun q : Site L => G9 q * (1 + s * gam q) * gam q ^ (2*k))
        ≤ av (fun q : Site L => (49/128) * gam q ^ (2*k) + ((75 + 49*s)/128 * gam q ^ (2*k+1) + ((10+75*s)/128 * gam q ^ (2*(k+1)) + ((10*s-10)/128 * gam q ^ (2*(k+1)+1)
            + ((5-10*s)/128 * gam q ^ (2*(k+2)) + ((5*s-1)/128 * gam q ^ (2*(k+2)+1) + (-s/128) * gam q ^ (2*(k+3)))))))) := av_mono fun q => by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (GP q) (pos q)) (ev2 q)
          refine this.trans (le_of_eq ?_)
          simp only [pow_succ, pow_mul, mul_add, pow_add]; ring
      _ = _ := by rw [av_add, av_add, av_add, av_add, av_add, av_add, av_smul, av_smul, av_smul, av_smul, av_smul, av_smul, av_smul, m0, m1, m2, m3, m4, m5, m6]
      _ ≤ e9 k := by
        have a1 := uu_le (k+1); have a2 := uu_le (k+2); have b1 := uu_pos (k+1); have b2 := uu_pos (k+2); have b3 := uu_pos (k+3)
        have c1 : uu (k+2)^2 ≤ uu (k+1)^2 := pow_le_pow_left₀ b2.le a1 2
        have c2 : uu (k+3)^2 ≤ uu (k+2)^2 := pow_le_pow_left₀ b3.le a2 2
        unfold e9; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 75 * uu (k+1)^2 - 10 * uu (k+2)^2 - uu (k+3)^2 by nlinarith [sq_nonneg (uu (k+1))])]
#print axioms I_9_proof
end FH.HX
