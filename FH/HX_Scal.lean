/-
FH.HX_Scal: large powers (fact (ii) of I.5, with 10/k in place of 2/k) and `scal_split`: `scal` is bounded by finitely many moments.
-/
import FH.HX_Walk

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

lemma tele {x : ℝ} (hx : 0 < x) (n : ℕ) : ∑ m ∈ Finset.range n, ((m:ℝ)+1) / (1 + x * ((m:ℝ)+1)^2)^2 ≤ (1 - 1 / (1 + x * (n:ℝ)^2)) / x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hA : 0 < 1 + x * (n:ℝ)^2 := by positivity
    have hB : 0 < 1 + x * ((n:ℝ)+1)^2 := by positivity
    have : ((n:ℝ)+1) / (1 + x * ((n:ℝ)+1)^2)^2 ≤ (1 / (1 + x * (n:ℝ)^2) - 1 / (1 + x * ((n:ℝ)+1)^2)) / x := by
      rw [div_sub_div _ _ hA.ne' hB.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 + x * (n:ℝ)^2 ≤ 1 + x * ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ((n:ℝ)+1) * ((1 + x * (n:ℝ)^2) * (1 + x * ((n:ℝ)+1)^2) * x) ≤ ((n:ℝ)+1) * ((1 + x * ((n:ℝ)+1)^2) * (1 + x * ((n:ℝ)+1)^2) * x) := by gcongr
      have h3 : (1 * (1 + x * ((n:ℝ)+1)^2) - (1 + x * (n:ℝ)^2) * 1) = x * (2*n+1) := by ring
      rw [h3]; nlinarith [mul_pos hx (pow_pos hB 2), Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_pos hx (pow_pos hB 2)).le]
    push_cast
    calc _ ≤ (1 - 1 / (1 + x * (n:ℝ)^2)) / x + (1 / (1 + x * (n:ℝ)^2) - 1 / (1 + x * ((n:ℝ)+1)^2)) / x := add_le_add ih this
      _ = _ := by ring
lemma pi_gt : 3 ≤ Real.pi := by
  have h := sin_sq_le (Real.pi / 6); rw [Real.sin_pi_div_six] at h; nlinarith [Real.pi_pos]
section Av
variable {L : ℕ} [NeZero L]
/-- maximum index of a momentum -/
def mx (q : Site L) : ℕ := max (rep L q.1).natAbs (rep L q.2).natAbs
lemma card_eq_rep (m : ℕ) : (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs = m).card ≤ 2 := by
  have : ((Finset.univ.filter fun k : ZMod L => (rep L k).natAbs = m).image (rep L)) ⊆ {(m:ℤ), -(m:ℤ)} := by
    intro z hz; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← Finset.card_image_of_injective _ (fun a b h => rep_inj h)]
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
lemma card_le_rep (m : ℕ) : (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs ≤ m).card ≤ 2 * m + 1 := by
  have : ((Finset.univ.filter fun k : ZMod L => (rep L k).natAbs ≤ m).image (rep L)) ⊆ Finset.Icc (-(m:ℤ)) m := by
    intro z hz; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc]; omega
  rw [← Finset.card_image_of_injective _ (fun a b h => rep_inj h)]
  refine (Finset.card_le_card this).trans ?_
  rw [Int.card_Icc]; omega
lemma card_mx (m : ℕ) : (Finset.univ.filter fun q : Site L => mx q = m).card ≤ 4 * (2 * m + 1) := by
  have : (Finset.univ.filter fun q : Site L => mx q = m) ⊆
      (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs = m) ×ˢ (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs ≤ m) ∪
      (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs ≤ m) ×ˢ (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs = m) := by
    intro q hq; have := (Finset.mem_filter.mp hq).2; unfold mx at this
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  have h1 := card_eq_rep (L := L) m; have h2 := card_le_rep (L := L) m
  calc _ ≤ 2 * (2*m+1) + (2*m+1) * 2 := add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h2 h1)
    _ = _ := by ring
lemma mx_lt (q : Site L) : mx q < L := by
  have h1 := rep_bd q.1; have h2 := rep_bd q.2; have := NeZero.pos L
  have a1 : 2 * (rep L q.1).natAbs ≤ L := by have : (2:ℝ) * ((rep L q.1).natAbs : ℝ) ≤ L := by rw [Nat.cast_natAbs]; push_cast; exact h1
                                             exact_mod_cast this
  have a2 : 2 * (rep L q.2).natAbs ≤ L := by have : (2:ℝ) * ((rep L q.2).natAbs : ℝ) ≤ L := by rw [Nat.cast_natAbs]; push_cast; exact h2
                                             exact_mod_cast this
  unfold mx; omega
lemma mx_pos {q : Site L} (h : q ≠ 0) : 1 ≤ mx q := by
  by_contra hc; apply h; unfold mx at hc
  exact Prod.ext ((rep_eq_zero _).mp (by omega)) ((rep_eq_zero _).mp (by omega))
/-- gap at index distance `m` -/
lemma gam_mx (q : Site L) : gam q ≤ 1 - 9/4 * (mx q : ℝ)^2 / (L:ℝ)^2 := by
  have h := dq_quarter q; unfold dq at h
  have hL := Lpos (L := L)
  have e : ∀ k : ZMod L, (mom L k)^2 = (2 * Real.pi)^2 * ((rep L k).natAbs : ℝ)^2 / (L:ℝ)^2 := fun k => by
    unfold mom; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; ring
  have h3 : (36:ℝ) ≤ (2 * Real.pi)^2 := by nlinarith [pi_gt]
  have c : (mx q : ℝ)^2 ≤ ((rep L q.1).natAbs : ℝ)^2 + ((rep L q.2).natAbs : ℝ)^2 := by
    unfold mx; rcases le_total (rep L q.1).natAbs (rep L q.2).natAbs with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ((rep L q.1).natAbs : ℝ)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ((rep L q.2).natAbs : ℝ)]
  have p : pj q false = mom L q.1 := rfl
  have p' : pj q true = mom L q.2 := rfl
  rw [p, p', e, e, ← add_div, ← mul_add] at h
  have : 36 * (mx q : ℝ)^2 / (L:ℝ)^2 ≤ (2 * Real.pi)^2 * (((rep L q.1).natAbs : ℝ)^2 + ((rep L q.2).natAbs : ℝ)^2) / (L:ℝ)^2 := by
    gcongr
  have e2 : 36 * (mx q : ℝ)^2 / (L:ℝ)^2 = 16 * (9/4 * (mx q : ℝ)^2 / (L:ℝ)^2) := by ring
  linarith
lemma pow_dec {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : (1 - a)^(2*k) ≤ 1 / (1 + k * a)^2 := by
  have h : (1 - a)^k ≤ 1 / (1 + k * a) := by
    rw [le_div_iff₀ (by positivity)]
    have b := one_add_mul_le_pow (a := a) (by linarith) k
    calc _ ≤ (1 - a)^k * (1 + a)^k := mul_le_mul_of_nonneg_left b (pow_nonneg (by linarith) k)
      _ = (1 - a^2)^k := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_comm 2 k, pow_mul]
  calc _ ≤ (1 / (1 + k * a))^2 := pow_le_pow_left₀ (pow_nonneg (by linarith) k) h 2
    _ = _ := by rw [div_pow, one_pow]
/-- shift by the corner `(π,π)` -/
def cor (L : ℕ) [NeZero L] : Site L := (((L/2 : ℕ) : ZMod L), ((L/2 : ℕ) : ZMod L))
lemma gam_sh (hE : Even L) (q : Site L) : gam (q + cor L) = - gam q := by
  have hL := Lpos (L := L)
  let c : Site L := cor L
  have cs : ∀ (q : Site L) (j : Bool), Real.cos (pj (q + c) j) = - Real.cos (pj q j) := by
    intro q j
    rw [cos_pj, cos_pj, cos_chi, cos_chi, chi_add', Complex.mul_re]
    have : chi c (e1 L j) = -1 := by
      rw [chi_om, dt_e1]
      have h2 : co c j = (((L/2 : ℕ) : ℤ) : ZMod L) := by rw [Int.cast_natCast]; cases j <;> rfl
      rw [h2, om_int]; unfold omz
      obtain ⟨m, hm⟩ := hE
      have h3 : L / 2 = m := by omega
      have h4 : (L:ℂ) = 2 * m := by rw [hm]; push_cast; ring
      have h5 : (m:ℂ) ≠ 0 := by have := NeZero.pos L; exact_mod_cast (show m ≠ 0 by omega)
      rw [h3, h4, ← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp
    rw [this]; simp
  unfold gam; show (Real.cos (pj (q + c) false) + _) / 2 = _; rw [cs, cs]; ring
/-- (ii) with a slightly larger constant -/
theorem av_large (hE : Even L) {k : ℕ} (hk : 1 ≤ k) : av (fun q : Site L => if |gam q| < 1 then gam q ^ (2*k) else 0) ≤ 32/3 / k := by
  have hL := Lpos (L := L)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set x : ℝ := k * (9/4 / (L:ℝ)^2) with hx
  have hx0 : 0 < x := by positivity
  let F : ℕ → ℝ := fun m => if m = 0 then 0 else 1 / (1 + x * (m:ℝ)^2)^2
  have F0 : ∀ m, 0 ≤ F m := fun m => by simp only [F]; split_ifs <;> positivity
  let c : Site L := cor L
  have gs : ∀ q : Site L, gam (q + c) = - gam q := gam_sh hE
  have bd : ∀ q : Site L, 0 ≤ gam q → gam q < 1 → gam q ^ (2*k) ≤ F (mx q) := by
    intro q h0 h1
    have hq : q ≠ 0 := by rintro rfl; have : gam (0 : Site L) = 1 := by unfold gam; rw [pj_zero, pj_zero]; simp
                          linarith
    have hm := mx_pos hq
    have hg := gam_mx q
    simp only [F]; rw [if_neg (by omega)]
    have := pow_dec (a := 9/4 * (mx q : ℝ)^2 / (L:ℝ)^2) (by positivity) (by linarith) k
    calc _ ≤ (1 - 9/4 * (mx q : ℝ)^2 / (L:ℝ)^2)^(2*k) := pow_le_pow_left₀ h0 hg _
      _ ≤ _ := this
      _ = _ := by rw [hx]; congr 2; ring
  have pt : ∀ q : Site L, (if |gam q| < 1 then gam q ^ (2*k) else 0) ≤ F (mx q) + F (mx (q + c)) := by
    intro q; split_ifs with h
    · rw [abs_lt] at h
      rcases le_total 0 (gam q) with h0 | h0
      · linarith [bd q h0 h.2, F0 (mx (q + c))]
      · have := bd (q + c) (by rw [gs]; linarith) (by rw [gs]; linarith)
        rw [gs, Even.neg_pow (even_two_mul k)] at this; linarith [F0 (mx q)]
    · exact add_nonneg (F0 _) (F0 _)
  have sF : ∑ q : Site L, F (mx q) ≤ 12 / x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range L) (g := mx) (fun q _ => Finset.mem_range.mpr (mx_lt q))]
    obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    have e1 : ∀ m ∈ Finset.range L, ∑ q ∈ Finset.univ.filter (fun q : Site L => mx q = m), F (mx q) ≤ 12 * m * F m := by
      intro m _
      rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : m = 0
      · subst h0; simp [F]
      refine mul_le_mul_of_nonneg_right ?_ (F0 m)
      have := card_mx (L := L) m
      have h1 : (Finset.univ.filter fun q : Site L => mx q = m).card ≤ 12 * m := by omega
      exact_mod_cast h1
    refine (Finset.sum_le_sum e1).trans ?_
    have e2 : ∑ m ∈ Finset.range L, 12 * (m:ℝ) * F m = 12 * ∑ m ∈ Finset.range n, ((m:ℝ)+1) / (1 + x * ((m:ℝ)+1)^2)^2 := by
      rw [show Finset.range L = Finset.range (n+1) by rw [hn], Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      simp only [F]; rw [if_neg (by omega)]; push_cast; ring
    rw [e2]
    have := tele hx0 n
    have h3 : (1 - 1 / (1 + x * (n:ℝ)^2)) / x ≤ 1 / x := by
      gcongr; have : 0 ≤ 1 / (1 + x * (n:ℝ)^2) := by positivity
      linarith
    calc _ ≤ 12 * (1 / x) := by linarith
      _ = _ := by ring
  have sF' : ∑ q : Site L, F (mx (q + c)) ≤ 12 / x := by
    have := Equiv.sum_comp (Equiv.addRight c) fun q => F (mx q)
    exact (le_of_eq this).trans sF
  calc _ ≤ av (fun q => F (mx q) + F (mx (q + c))) := av_mono pt
    _ ≤ (Nn L)⁻¹ * (12 / x + 12 / x) := by unfold av; rw [Finset.sum_add_distrib]; exact mul_le_mul_of_nonneg_left (add_le_add sF sF') (inv_nonneg.mpr Nn_pos.le)
    _ = _ := by rw [hx]; unfold Nn; field_simp; norm_num

lemma uk_step {k : ℕ} (hk : 2 ≤ k) : uu k / k ≤ 6/5 * (1 / Real.sqrt ((k-1:ℕ):ℝ) - 1 / Real.sqrt k) := by
  have k0 : (0:ℝ) < k := by positivity
  have k1 : (0:ℝ) < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have kc : ((k-1:ℕ):ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set p := Real.sqrt ((k-1:ℕ):ℝ); set r := Real.sqrt (k:ℝ)
  have hp : 0 < p := Real.sqrt_pos.mpr k1
  have hr : 0 < r := Real.sqrt_pos.mpr k0
  have p2 : p^2 = k - 1 := by rw [← kc]; exact Real.sq_sqrt k1.le
  have r2 : r^2 = k := Real.sq_sqrt k0.le
  have hu := uu_sq k; have hu0 := uu_pos k
  have pr : p ≤ r := Real.sqrt_le_sqrt (by rw [kc]; linarith)
  have h1 : uu k * r ≤ 3/5 := by
    refine abs_le_of_sq_le_sq' (a := uu k * r) (b := 3/5) ?_ (by norm_num) |>.2
    rw [mul_pow, r2]; nlinarith [sq_nonneg (uu k)]
  have e : 1 / p - 1 / r = 1 / (p * r * (p + r)) := by
    have : (r - p) * (p + r) = 1 := by nlinarith
    field_simp; linarith
  rw [e, ← r2, div_le_iff₀ (by positivity), mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h2 : p * (p + r) ≤ r * (r + r) := mul_le_mul pr (by linarith) (by positivity) hr.le
  calc uu k * (p * r * (p + r)) = uu k * r * (p * (p + r)) := by ring
    _ ≤ 3/5 * (r * (r + r)) := mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = _ := by ring
lemma uk_tail {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (hn : K ≤ n) : ∑ k ∈ Finset.Ico (K+1) (n+1), uu k / k ≤ 6/5 * (1 / Real.sqrt K - 1 / Real.sqrt n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have := uk_step (k := n+1) (by omega); rw [Nat.add_sub_cancel] at this; linarith

/-- the average with the square root is controlled by the powers up to `K` -/
theorem scal_split (hE : Even L) {G : Site L → ℝ} {s gm A : ℝ} {K : ℕ} (hK : 1 ≤ K) (h0 : ∀ q, 0 ≤ G q * (1 + s * gam q)) (h1 : ∀ q, G q * (1 + s * gam q) ≤ gm)
    (hA : ∑ k ∈ Finset.range (K+1), uu k * av (fun q : Site L => G q * (1 + s * gam q) * gam q ^ (2*k)) ≤ A) : scal G s ≤ A + 13 * gm / Real.sqrt K := by
  have hK0 : (0:ℝ) < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have gm0 : 0 ≤ gm := (h0 0).trans (h1 0)
  let W : Site L → ℝ := fun q => G q * (1 + s * gam q)
  have ev2 : ∀ (q : Site L) (k : ℕ), 0 ≤ gam q ^ (2*k) := fun q k => (even_two_mul k).pow_nonneg _
  have fin : ∀ M : ℕ, K ≤ M → av (fun q : Site L => if |gam q| < 1 then W q * RR M (gam q ^ 2) else 0) ≤ A + 13 * gm / Real.sqrt K := by
    intro M hM
    have e : (fun q : Site L => if |gam q| < 1 then W q * RR M (gam q ^ 2) else 0) = fun q => ∑ k ∈ Finset.range (M+1), uu k * (if |gam q| < 1 then W q * gam q ^ (2*k) else 0) := by
      funext q; split_ifs
      · unfold RR; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_mul]; ring
      · simp
    rw [e, av_sum]; simp only [av_smul]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (K+1)) (by omega), ← Finset.range_eq_Ico]
    have p1 : ∑ k ∈ Finset.range (K+1), uu k * av (fun q : Site L => if |gam q| < 1 then W q * gam q ^ (2*k) else 0) ≤ A := by
      refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (av_mono fun q => ?_) (uu_pos k).le).trans hA
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (h0 q) (ev2 q k)
    have p2 : ∑ k ∈ Finset.Ico (K+1) (M+1), uu k * av (fun q : Site L => if |gam q| < 1 then W q * gam q ^ (2*k) else 0) ≤ gm * (32/3) * (6/5 * (1 / Real.sqrt K - 1 / Real.sqrt M)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (uk_tail hK M hM) (by positivity))
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have a1 : av (fun q : Site L => if |gam q| < 1 then W q * gam q ^ (2*k) else 0) ≤ gm * (32/3 / k) := by
        calc _ ≤ av (fun q : Site L => gm * (if |gam q| < 1 then gam q ^ (2*k) else 0)) := av_mono fun q => by
              split_ifs
              · exact mul_le_mul_of_nonneg_right (h1 q) (ev2 q k)
              · simp
          _ = gm * av (fun q : Site L => if |gam q| < 1 then gam q ^ (2*k) else 0) := av_smul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (av_large hE hk1) gm0
      calc _ ≤ uu k * (gm * (32/3 / k)) := mul_le_mul_of_nonneg_left a1 (uu_pos k).le
        _ = _ := by ring
    have p3 : gm * (32/3) * (6/5 * (1 / Real.sqrt K - 1 / Real.sqrt M)) ≤ 13 * gm / Real.sqrt K := by
      have : 0 ≤ 1 / Real.sqrt (M:ℝ) := by positivity
      have h3 : gm * (32/3) * (6/5 * (1 / Real.sqrt K - 1 / Real.sqrt M)) ≤ gm * (32/3) * (6/5 * (1 / Real.sqrt K)) := by gcongr; linarith
      refine h3.trans ?_
      rw [show 13 * gm / Real.sqrt (K:ℝ) = gm * 13 * (1 / Real.sqrt K) by ring]
      have : 0 ≤ gm * (1 / Real.sqrt (K:ℝ)) := by positivity
      nlinarith
    linarith
  -- the limit
  have lim : Tendsto (fun M : ℕ => av (fun q : Site L => if |gam q| < 1 then W q * Real.sqrt ((1 - (2*(M:ℝ)+1) * (gam q ^ 2)^M / (1 - gam q ^ 2)) / (1 - gam q ^ 2)) else 0)) atTop (𝓝 (scal G s)) := by
    unfold av scal; refine Tendsto.const_mul _ (tendsto_finset_sum _ fun q _ => ?_)
    by_cases h : |gam q| < 1
    · simp only [if_pos h]
      have h2 : gam q ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr h
      have t0 : Tendsto (fun M : ℕ => (2*(M:ℝ)+1) * (gam q ^ 2)^M / (1 - gam q ^ 2)) atTop (𝓝 0) := by
        have a := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg (gam q)) h2
        have b := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (gam q)) h2
        have := ((a.const_mul 2).add b).div_const (1 - gam q ^ 2)
        simp only [mul_zero, add_zero, zero_div] at this
        exact this.congr fun M => by ring
      have := (((tendsto_const_nhds (x := (1:ℝ))).sub t0).div_const (1 - gam q ^ 2)).sqrt.const_mul (W q)
      rw [sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one] at this
      rw [show G q * (1 + s * gam q) / Real.sqrt (1 - gam q ^ 2) = W q * (1 / Real.sqrt (1 - gam q ^ 2)) by ring]; exact this
    · simp only [if_neg h]; exact tendsto_const_nhds
  refine le_of_tendsto lim (eventually_atTop.mpr ⟨K, fun M hM => ?_⟩)
  refine le_trans (av_mono fun q => ?_) (fin M hM)
  split_ifs with h
  · have h2 : gam q ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr h
    refine mul_le_mul_of_nonneg_left ?_ (h0 q)
    rw [Real.sqrt_le_left (RR_nonneg M (sq_nonneg _)), div_le_iff₀ (by linarith), mul_comm (RR M (gam q ^ 2) ^ 2)]
    exact RR_low M (sq_nonneg _) h2
  · exact le_rfl
end Av
#print axioms scal_split
end FH.HX
