/-
FH.HX_XT: one shell of Theorem H.16 for an abstract system: (H38), (H39), (H42), (H43); port of FH.HX_TZA to FH.HX_TZC for every cutoff `Ct`.
-/
import FH.HX_XS
import FH.HX_TZC

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3 N1 pinf0 pinf_p kap2_p kap2_lb kap2_ub pinf_tri pinf_ng Sh Dk Sh_card mk_0 mk_le pinf_g cc1 cc1_eq cc1_pos lc rpow_s)

section S
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
variable {β : ℝ}
/-- the cutoff `λ` at scale `s³² = u⁸`, `u = s⁴` -/
structure Ct {L : ℕ} (lm : HI.Site L → ℝ) (s : ℝ) : Prop where
  c0 : lm 0 = 1
  c1 : ∀ q, 0 ≤ lm q
  c2 : ∀ q, lm q ≤ 1
  c3 : ∀ q, lm q ≠ 0 → pinf q ≤ s^32
  c4 : ∀ q, lm q ≠ 1 → s^32/2 < pinf q
lemma gp_le (ρ : Matrix n n ℂ) (ν : ℝ) {lm : HI.Site L → ℝ} (h0 : ∀ q, 0 ≤ lm q) (h1 : ∀ q, lm q ≤ 1) (p : HI.Site L) :
    gp ρ ν lm p ≤ ∑ q ∈ Finset.univ.filter (fun q => q ≠ 0 ∧ lm q ≠ 1), 32 * (pinf q ^ 2)⁻¹ * sn ρ (nt n ν (p + q)) ^ 2 := by
  unfold gp; rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
  split_ifs with h
  · have k : ∀ j, ‖Pm.mk lm j q‖^2 ≤ 16 * (pinf q ^ 2)⁻¹ := fun j => by
      have := pow_le_pow_left₀ (norm_nonneg _) (mk_le h0 h1 j h.1) 2; rw [mul_pow, inv_pow] at this; linarith
    rw [Fintype.sum_bool]
    have a := mul_le_mul_of_nonneg_right (k true) (sq_nonneg (sn ρ (nt n ν (p + q)))); have b := mul_le_mul_of_nonneg_right (k false) (sq_nonneg (sn ρ (nt n ν (p + q)))); linarith
  · have : ∀ j, Pm.mk lm j q = 0 := fun j => by
      by_cases z : q = 0
      · rw [z, mk_0]
      · have : lm q = 1 := by by_contra e; exact h ⟨z, e⟩
        unfold Pm.mk; rw [this]; simp
    simp only [this]; simp
/-- the Green sum -/
def Gs (L : ℕ) [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [SysN L n] (ρ : Matrix n n ℂ) : ℝ := ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (nq n p) ^ 2 / kap2 p
lemma Gs0 (ρ : Matrix n n ℂ) : 0 ≤ Gs L ρ := Finset.sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (kap2_p (Finset.ne_of_mem_erase hp)).le
lemma gp_dl (ρ : Matrix n n ℂ) (ν : ℝ) : gp ρ ν Pm.dl (0 : HI.Site L) ≤ 64 * Gs L ρ := by
  refine (gp_le ρ ν (fun q => by unfold Pm.dl; split_ifs <;> norm_num) (fun q => by unfold Pm.dl; split_ifs <;> norm_num) 0).trans ?_
  unfold Gs; rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.erase 0) (fun q hq => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).2.1, Finset.mem_univ _⟩) fun q _ _ => by positivity) (Finset.sum_le_sum fun q hq => ?_)
  have hq := Finset.ne_of_mem_erase hq
  rw [zero_add, nt_ne hq, div_eq_mul_inv]
  have : (pinf q ^ 2)⁻¹ ≤ 2 * (kap2 q)⁻¹ := by
    have := kap2_ub q; have k0 := kap2_p hq; have p0 := pinf_p hq
    rw [← div_eq_mul_inv, le_div_iff₀ k0, inv_mul_le_iff₀ (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_right this (sq_nonneg (sn ρ (nq n q))); linarith
/-- mass of the density in a disk -/
lemma low_mass (ρ : Matrix n n ℂ) {v : ℝ} (hv : 0 < v) : ∑ k ∈ Dk L v, sn ρ (nq n k) ^ 2 ≤ 2 * v^2 * Gs L ρ := by
  unfold Gs; rw [Finset.mul_sum]
  have m : ∀ q ∈ Dk L v, q ≠ 0 := fun q hq e => by have := (Finset.mem_filter.mp hq).2.1; rw [e, (pinf_eq_zero _).mpr rfl] at this; exact lt_irrefl _ this
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => Finset.mem_erase.mpr ⟨m q hq, Finset.mem_univ _⟩) fun q hq _ => mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (kap2_p (Finset.ne_of_mem_erase hq)).le))
  have k0 := kap2_p (m q hq)
  have a : kap2 q ≤ 2 * v^2 := (kap2_ub q).trans (by have := pow_le_pow_left₀ (pinf0 q) (Finset.mem_filter.mp hq).2.2 2; linarith)
  rw [← mul_div_assoc, le_div_iff₀ k0, mul_comm]; exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
set_option maxHeartbeats 1000000 in
/-- **(H39)**, shell sum -/
lemma gp_shell {ρ : Matrix n n ℂ} {ν C2 Cz s : ℝ} {lm : HI.Site L → ℝ} (ct : Ct lm s) (hC2 : 1 ≤ C2) (hCz : 1 ≤ Cz) (hs : 0 < s) (hs1 : s ≤ 1/2) (hk : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32/2 < pinf q), (pinf q ^ 2)⁻¹ ≤ C2 * (s^2)⁻¹ * Nn L)
    (hz : (Nn L)^2 * sn ρ (nt n ν (0 : HI.Site L)) ^ 2 ≤ Cz * (1 + Gs L ρ)) (hg : 1 / Nn L ≤ (s^4)^2) :
    ∑ p ∈ Sh L (s^4), gp ρ ν lm p ≤ 1000 * C2 * Cz * s^6 * (1 + Gs L ρ) * Nn L := by
  classical
  have N0 := Nn_pos (L := L)
  have G0 := Gs0 (L := L) ρ
  set v := s^4 with hv
  have v0 : 0 < v := by positivity
  let I : HI.Site L → ℝ := fun k => ∑ p ∈ Sh L v, if s^32/2 < pinf (k - p) then (pinf (k - p) ^ 2)⁻¹ else 0
  have step : ∑ p ∈ Sh L v, gp ρ ν lm p ≤ ∑ k, 32 * sn ρ (nt n ν k) ^ 2 * I k := by
    have a : ∀ p ∈ Sh L v, gp ρ ν lm p ≤ ∑ k, 32 * sn ρ (nt n ν k) ^ 2 * (if s^32/2 < pinf (k - p) then (pinf (k - p) ^ 2)⁻¹ else 0) := fun p _ => by
      refine (gp_le ρ ν ct.c1 ct.c2 p).trans ?_
      rw [← Equiv.sum_comp (Equiv.addLeft p), Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
      show _ ≤ 32 * sn ρ (nt n ν (p + q)) ^ 2 * (if s^32/2 < pinf (p + q - p) then (pinf (p + q - p) ^ 2)⁻¹ else 0)
      simp only [add_sub_cancel_left]
      by_cases h : s^32/2 < pinf q
      · rw [if_pos h]; split_ifs
        · exact le_of_eq (by ring)
        · positivity
      · rw [if_neg h, if_neg, mul_zero]; rintro ⟨_, h2⟩; exact h (ct.c4 _ h2)
    refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have I0 : ∀ k, 0 ≤ I k := fun k => Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  have I1 : ∀ k, I k ≤ C2 * (s^2)⁻¹ * Nn L := fun k => by
    refine le_trans ?_ hk
    refine (Finset.sum_le_univ_sum_of_nonneg fun p => by split_ifs <;> positivity).trans (le_of_eq ?_)
    rw [Finset.sum_filter]; exact Equiv.sum_comp (Equiv.subLeft k) (fun q => if s^32/2 < pinf q then (pinf q ^ 2)⁻¹ else 0)
  have I2 : ∀ k, 2 * v < pinf k → I k ≤ 8 * v^2 * Nn L * (kap2 k)⁻¹ := fun k hk2 => by
    have pk : 0 < pinf k := by linarith
    have k0 : k ≠ 0 := fun e => by rw [e, (pinf_eq_zero _).mpr rfl] at pk; exact lt_irrefl _ pk
    have b : ∀ p ∈ Sh L v, (if s^32/2 < pinf (k - p) then (pinf (k - p) ^ 2)⁻¹ else 0) ≤ 4 * (pinf k ^ 2)⁻¹ := fun p hp => by
      have hp := (Finset.mem_filter.mp hp).2
      have t := pinf_tri (k - p) p; rw [sub_add_cancel] at t
      have h : pinf k / 2 ≤ pinf (k - p) := by linarith
      have : (pinf (k - p) ^ 2)⁻¹ ≤ 4 * (pinf k ^ 2)⁻¹ := by
        have := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 2)
        refine this.trans (le_of_eq ?_); field_simp; norm_num
      split_ifs; exacts [this, by positivity]
    refine (Finset.sum_le_sum b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have c := Sh_card (L := L) v0
    have d : (pinf k ^ 2)⁻¹ ≤ 2 * (kap2 k)⁻¹ := by
      have := kap2_ub k; have q0 := kap2_p k0
      rw [← div_eq_mul_inv, le_div_iff₀ q0, inv_mul_le_iff₀ (by positivity)]; linarith
    calc _ ≤ v^2 * Nn L * (4 * (2 * (kap2 k)⁻¹)) := mul_le_mul c (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have rz : sn ρ (nt n ν (0 : HI.Site L)) ^ 2 ≤ Cz * (1 + Gs L ρ) * v^2 := by
    have h1 : sn ρ (nt n ν (0 : HI.Site L)) ^ 2 ≤ Cz * (1 + Gs L ρ) * (1 / Nn L) := by
      have : sn ρ (nt n ν (0 : HI.Site L)) ^ 2 ≤ Nn L * sn ρ (nt n ν (0 : HI.Site L)) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) N1
      rw [mul_one_div, le_div_iff₀ N0]
      have := mul_le_mul_of_nonneg_left this N0.le; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have low := low_mass (L := L) ρ (v := 2 * v) (by positivity)
  have split : ∑ k, 32 * sn ρ (nt n ν k) ^ 2 * I k ≤ 32 * sn ρ (nt n ν (0 : HI.Site L)) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) + (∑ k ∈ Dk L (2 * v), 32 * sn ρ (nq n k) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) + ∑ k ∈ Finset.univ.erase (0 : HI.Site L), 32 * sn ρ (nq n k) ^ 2 * (8 * v^2 * Nn L * (kap2 k)⁻¹)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L))]
    refine add_le_add (mul_le_mul_of_nonneg_left (I1 0) (by positivity)) ?_
    have : ∑ k ∈ Dk L (2 * v), 32 * sn ρ (nq n k) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) = ∑ k ∈ Finset.univ.erase (0 : HI.Site L), if pinf k ≤ 2 * v then 32 * sn ρ (nq n k) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q; simp only [Dk, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      refine and_congr_left fun _ => ⟨fun h e => by rw [e, (pinf_eq_zero _).mpr rfl] at h; exact lt_irrefl _ h, pinf_p⟩
    rw [this, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.ne_of_mem_erase hk; have q0 := kap2_p hk
    rw [nt_ne hk]; split_ifs with h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (I1 k) (by positivity)) (by positivity)
    · rw [zero_add]; exact mul_le_mul_of_nonneg_left (I2 k (not_le.mp h)) (by positivity)
  have e3 : ∑ k ∈ Finset.univ.erase (0 : HI.Site L), 32 * sn ρ (nq n k) ^ 2 * (8 * v^2 * Nn L * (kap2 k)⁻¹) = 256 * v^2 * Nn L * Gs L ρ := by
    unfold Gs; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring
  rw [e3, ← Finset.sum_mul, ← Finset.mul_sum] at split
  refine step.trans (split.trans ?_)
  have q1 : 0 ≤ C2 * (s^2)⁻¹ * Nn L := by positivity
  have x1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rz (show (0:ℝ) ≤ 32 by norm_num)) q1
  have x2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 32 by norm_num)) q1
  have vs : v^2 * (s^2)⁻¹ = s^6 := by rw [hv]; field_simp
  have vs2 : v^2 ≤ s^6 := by rw [hv, ← pow_mul]; exact pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
  have y1 : 32 * (Cz * (1 + Gs L ρ) * v^2) * (C2 * (s^2)⁻¹ * Nn L) = 32 * C2 * Cz * s^6 * (1 + Gs L ρ) * Nn L := by rw [← vs]; ring
  have y2 : 32 * (2 * (2 * v)^2 * Gs L ρ) * (C2 * (s^2)⁻¹ * Nn L) = 256 * C2 * s^6 * Gs L ρ * Nn L := by rw [← vs]; ring
  rw [y1] at x1; rw [y2] at x2
  have w : 0 ≤ s^6 * Gs L ρ * Nn L := by positivity
  have w' : 0 ≤ s^6 * (1 + Gs L ρ) * Nn L := by positivity
  have q6 : 0 ≤ s^6 * Nn L := by positivity
  have w2 : s^6 * Gs L ρ * Nn L ≤ s^6 * (1 + Gs L ρ) * Nn L := by nlinarith
  have cc : 1 ≤ C2 * Cz := one_le_mul_of_one_le_of_one_le hC2 hCz
  have c2 : C2 ≤ C2 * Cz := le_mul_of_one_le_right (by linarith) hCz
  have z1 : 256 * C2 * s^6 * Gs L ρ * Nn L ≤ 256 * C2 * Cz * s^6 * (1 + Gs L ρ) * Nn L := by
    have : C2 * (s^6 * Gs L ρ * Nn L) ≤ C2 * Cz * (s^6 * (1 + Gs L ρ) * Nn L) := mul_le_mul c2 w2 w (by positivity)
    linarith
  have z2 : 256 * v^2 * Nn L * Gs L ρ ≤ 256 * C2 * Cz * s^6 * (1 + Gs L ρ) * Nn L := by
    have a1 : v^2 * (Nn L * Gs L ρ) ≤ s^6 * (Nn L * Gs L ρ) := mul_le_mul_of_nonneg_right vs2 (by positivity)
    have a2 : 1 * (s^6 * Gs L ρ * Nn L) ≤ C2 * Cz * (s^6 * (1 + Gs L ρ) * Nn L) := mul_le_mul cc w2 w (by positivity)
    linarith
  have : 0 ≤ C2 * Cz * (s^6 * (1 + Gs L ρ) * Nn L) := by positivity
  linarith
/-- the indicator of `P ≤ c` -/
def lc (c : ℝ) : ℝ → ℝ := fun t => if t ≤ c then 1 else 0
/-- lower bound of `d(B†X)` -/
lemma low_c {c : ℝ} (c0 : 0 < c) {ρ : Matrix n n ℂ} (st : IsState ρ) (X : Matrix n n ℂ) : c * (sn ρ X ^ 2 - sn ρ (gP L n (lc c) * X) ^ 2) - 2 / Nn L * sn ρ X ^ 2 ≤ sn ρ ((bq n (0 : HI.Site L))ᴴ * X) ^ 2 := by
  have N0 := Nn_pos (L := L)
  let h : ℝ → ℝ := fun t => max t 0 - c * (1 - lc c (max t 0))
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    simp only [h, lc]; have := le_max_right t 0; split_ifs with k
    · linarith
    · push_neg at k; linarith
  have eP : gP L n h = Pop (bs L n) - (c:ℂ) • (1 - gP L n (lc c)) := by
    have : gP L n h = gP L n fun t => t - c * (1 - lc c t) := by
      rw [gP_fn, gP_fn]; exact fnP_ext (opN_b (L := L) (n := n) 0) fun t t0 _ => by simp only [h]; rw [max_eq_left t0]
    have k : gP L n (fun t => c * (1 - lc c t)) = (c:ℂ) • (1 - gP L n (lc c)) := by
      rw [← gP_one (L := L) (n := n), gP_fn (L := L) (fun _ => 1), gP_fn (L := L) (lc c), fnP_sub, gP_fn]
      unfold fnP; rw [fcal_def (P_he (bq n (0 : HI.Site L))), fcal_def (P_he (bq n (0 : HI.Site L))), ← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j; by_cases e : i = j
      · subst e; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; push_cast; norm_num
      · simp [e]
    rw [this, ← gP_id (L := L) (n := n), ← k, gP_fn, gP_fn, gP_fn, fnP_sub]
  have pos : 0 ≤ (ex ρ (Xᴴ * gP L n h * X)).re := by
    have e : gP L n h = (gP L n fun t => Real.sqrt (h t))ᴴ * gP L n fun t => Real.sqrt (h t) := by
      rw [gP_fn, gP_fn, fnP_h, fnP_mul]; congr 1; funext t; exact (Real.mul_self_sqrt (h0 t)).symm
    rw [e, show Xᴴ * ((gP L n fun t => Real.sqrt (h t))ᴴ * gP L n fun t => Real.sqrt (h t)) * X = ((gP L n fun t => Real.sqrt (h t)) * X)ᴴ * ((gP L n fun t => Real.sqrt (h t)) * X) by rw [conjTranspose_mul]; noncomm_ring]
    exact ex_sq_nn st _
  have lo2 : gP L n (lc c) = (gP L n (lc c))ᴴ * gP L n (lc c) := by
    rw [gP_fn, fnP_h, fnP_mul]; congr 1; funext t; unfold lc; split_ifs <;> simp
  have e1 : sn ρ (gP L n (lc c) * X) ^ 2 = (ex ρ (Xᴴ * gP L n (lc c) * X)).re := by
    rw [sn_sq st]; congr 2; nth_rewrite 3 [lo2]; rw [conjTranspose_mul]; noncomm_ring
  have cm : opN (brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ) ≤ 2 / Nn L := by
    have := bp_cm (L := L) (n := n) (0 : HI.Site L); rw [brk_swap]; exact (opN_smul' _ _).trans (by rw [norm_neg, norm_one, one_mul]; exact this)
  have e2 : sn ρ ((bq n (0 : HI.Site L))ᴴ * X) ^ 2 = (ex ρ (Xᴴ * gP L n h * X)).re + c * (sn ρ X ^ 2 - sn ρ (gP L n (lc c) * X) ^ 2) + (ex ρ (Xᴴ * brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ * X)).re := by
    rw [e1, sn_sq st, sn_sq st, eP]
    have : ((bq n (0 : HI.Site L))ᴴ * X)ᴴ * ((bq n (0 : HI.Site L))ᴴ * X) = Xᴴ * (Pop (bs L n) - (c:ℂ) • (1 - gP L n (lc c))) * X + (c:ℂ) • (Xᴴ * X - Xᴴ * gP L n (lc c) * X) + Xᴴ * brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ * X := by
      unfold brk Pop; rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_sub]; noncomm_ring
    rw [this, ex_add', ex_add', ex_smul', ex_sub', Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
  have b := (Complex.abs_re_le_norm _).trans ((sn_cs3 st X (brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ) X).trans (mul_le_mul_of_nonneg_right cm (mul_nonneg (sn_nn _) (sn_nn _))))
  rw [← pow_two] at b; have := neg_abs_le (ex ρ (Xᴴ * brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ * X)).re
  rw [e2]; linarith

/-- the small modes, from (H24) -/
lemma h24_w {K : ℝ} (hh : HI.H24 (bs L n) (Hs L n) β K) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1/2) : ∑ q ∈ Dk L u, sn (rG β (Hs L n)) (bq n q)ᴴ ^ 2 ≤ K * u^((1:ℝ)/2) := by
  have st := rG_state (Hs_h (L := L) (n := n)) β
  refine le_trans ?_ (hh.2.2 u u0 u1)
  unfold Dk; rw [Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
  by_cases h : 0 < pinf q ∧ pinf q ≤ u
  · rw [if_pos h, if_pos h, sn_sq st, conjTranspose_conjTranspose, gib_rG, gib_rG]
    exact le_add_of_nonneg_left (ex_sq_nn st _)
  · rw [if_neg h, if_neg h]
lemma rpow_s {s : ℝ} (hs : 0 < s) (n : ℕ) : (s^(2*n))^((1:ℝ)/2) = s^n := by
  rw [mul_comm, pow_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
/-- **(H38)** -/
lemma Rem_shell {ρ : Matrix n n ℂ} (st : IsState ρ) {s : ℝ} {lm : HI.Site L → ℝ} (ct : Ct lm s) : ∑ p, sn ρ (Rem (n := n) lm p) ^ 2 ≤ 9 * ∑ q ∈ Dk L (s^32), sn ρ (bq n q)ᴴ ^ 2 := by
  have N0 := Nn_pos (L := L)
  let c : HI.Site L → ℂ := fun q => if q = 0 then 0 else (lm q : ℂ)
  let Y : HI.Site L → Matrix n n ℂ := fun x => ∑ q, chi (-q) x • (c q • (bq n q)ᴴ)
  have e : ∀ p, Rem lm p = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • (nx n x * Y x) := fun p => by
    have h1 : ∀ q, (if q = 0 then 0 else (lm q : ℂ)) • (nq n (p + q) * (bq n q)ᴴ) = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • (nx n x * (chi (-q) x • (c q • (bq n q)ᴴ))) := fun q => by
      unfold nq; rw [smul_mul_assoc, Finset.sum_mul, smul_comm, Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [chi_add', map_mul, ← chi_negl q x, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul]; congr 1; show c q * _ = _; ring
    unfold Rem; rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.smul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = conj (chi p x) • (nx n x * ∑ q, _); rw [Finset.mul_sum, Finset.smul_sum]
  simp only [e]; rw [pars_b st, inv_mul_le_iff₀ N0]
  refine (Finset.sum_le_sum (g := fun x => 9 * sn ρ (Y x) ^ 2) fun x _ => (pow_le_pow_left₀ (sn_nn _) ((sn_mul st _ _).trans (mul_le_mul_of_nonneg_right (nx_le x) (sn_nn _))) 2).trans (le_of_eq (by ring))).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : ∑ x, sn ρ (Y x) ^ 2 = Nn L * ∑ q, sn ρ (c (-q) • (bq n (-q))ᴴ) ^ 2 := by
    rw [← pars_a st fun q => c (-q) • (bq n (-q))ᴴ]; refine Finset.sum_congr rfl fun x _ => ?_
    congr 2; exact (Equiv.sum_comp (Equiv.neg (HI.Site L)) (fun q => chi (-q) x • (c q • (bq n q)ᴴ))).symm.trans (Finset.sum_congr rfl fun q _ => by simp)
  rw [h2]; refine mul_le_mul_of_nonneg_left ?_ N0.le
  rw [show ∑ q, sn ρ (c (-q) • (bq n (-q))ᴴ) ^ 2 = ∑ q, sn ρ (c q • (bq n q)ᴴ) ^ 2 from Equiv.sum_comp (Equiv.neg (HI.Site L)) fun q => sn ρ (c q • (bq n q)ᴴ) ^ 2]
  unfold Dk; rw [Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
  rw [sn_smul st]
  by_cases z : q = 0
  · have : c q = 0 := if_pos z
    rw [this, norm_zero, zero_mul, zero_pow two_ne_zero]; split_ifs; exacts [sq_nonneg _, le_rfl]
  · have hc : c q = (lm q : ℂ) := if_neg z
    rw [hc]; by_cases h : pinf q ≤ s^32
    · rw [if_pos ⟨pinf_p z, h⟩, Complex.norm_real, Real.norm_of_nonneg (ct.c1 q)]
      exact pow_le_pow_left₀ (mul_nonneg (ct.c1 q) (sn_nn _)) (mul_le_of_le_one_left (sn_nn _) (ct.c2 q)) 2
    · have : lm q = 0 := by by_contra e; exact h (ct.c3 q e)
      rw [this, if_neg fun k => h k.2]; simp
lemma ls_sum {s : ℝ} (hs : 0 < s) {lm : HI.Site L → ℝ} (ct : Ct lm s) : ∑ q : HI.Site L, lm q ≤ 1 + 2 * (s^32)^2 * Nn L := by
  have h := FH.HX.Pm.card_disk (L := L) (show 0 < s^32 by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), ct.c0]
  refine add_le_add le_rfl (le_trans (Finset.sum_le_sum (g := fun q => if pinf q ≤ s^32 then (1:ℝ) else 0) fun q _ => ?_) (le_trans (le_of_eq ?_) h))
  · beta_reduce; split_ifs with k
    · exact ct.c2 q
    · exact le_of_eq (by by_contra e; exact k (ct.c3 q e))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2
  ext q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  exact and_congr_left fun _ => ⟨pinf_p, fun h e => by rw [e, (pinf_eq_zero _).mpr rfl] at h; exact lt_irrefl _ h⟩
set_option maxHeartbeats 1000000 in
/-- the sums `Sp` -/
lemma Sp_bd {ρ : Matrix n n ℂ} (st : IsState ρ) {s : ℝ} {lm : HI.Site L → ℝ} (ct : Ct lm s) (hs : 0 < s) (hs1 : s ≤ 1/2) {p : HI.Site L} (hp : p ∈ Sh L (s^4)) (hg : 1 / Nn L ≤ (s^4)^2) :
    Sp ρ lm p ^ 2 ≤ 60 * (s^4)^2 * (1 + Gs L ρ) := by
  have N0 := Nn_pos (L := L); have G0 := Gs0 (L := L) ρ
  set v := s^4 with hv
  have v0 : 0 < v := by positivity
  have hp := (Finset.mem_filter.mp hp).2
  have a1 : s^32 ≤ v / 4 := by
    have : s^32 = v * s^28 := by rw [hv]; ring
    have h2 : s^28 ≤ (1/2)^28 := pow_le_pow_left₀ hs.le hs1 28
    rw [this]; nlinarith [show ((1:ℝ)/2)^28 ≤ 1/4 by norm_num]
  have l0 : ∀ q, 0 ≤ lm q := ct.c1
  have l2 : ∀ q, lm q ^ 2 ≤ lm q := fun q => by have a := ct.c1 q; have b := ct.c2 q; nlinarith
  have b1 : ∑ q, sn ρ (bq n (-(p + q))) ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq ?_) (b_tot (L := L) st)
    exact Equiv.sum_comp ((Equiv.addLeft p).trans (Equiv.neg _)) fun k => sn ρ (bq n k) ^ 2
  have r1 : ∑ q, (lm q * sn ρ (nq n (p + q))) ^ 2 ≤ 2 * (2 * v)^2 * Gs L ρ := by
    refine le_trans ?_ (low_mass (L := L) ρ (v := 2 * v) (by positivity))
    unfold Dk; rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.addLeft p) (fun a => if 0 < pinf a ∧ pinf a ≤ 2 * v then sn ρ (nq n a) ^ 2 else 0)]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [Equiv.coe_addLeft]
    by_cases h : pinf q ≤ s^32
    · have t1 := pinf_tri p q
      have t2 := pinf_tri (p + q) (-q); rw [add_neg_cancel_right, pinf_ng] at t2
      rw [if_pos ⟨by linarith, by linarith⟩]; exact pow_le_pow_left₀ (mul_nonneg (ct.c1 q) (sn_nn _)) (mul_le_of_le_one_left (sn_nn _) (ct.c2 q)) 2
    · have z : lm q = 0 := by by_contra e; exact h (ct.c3 q e)
      rw [z, zero_mul, zero_pow two_ne_zero]; split_ifs; exacts [sq_nonneg _, le_rfl]
  have b1' : 0 ≤ ∑ q, sn ρ (bq n (-(p + q))) ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
  have t1 : (∑ q, lm q * sn ρ (nq n (p + q)) * sn ρ (bq n (-(p + q)))) ^ 2 ≤ 8 * v^2 * Gs L ρ := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul r1 b1 b1' (by positivity)).trans (le_of_eq (by ring)))
  have ll := ls_sum (L := L) hs ct
  have ll0 : 0 ≤ ∑ q : HI.Site L, lm q := Finset.sum_nonneg fun q _ => l0 q
  have t2 : (∑ q, lm q * sn ρ (bq n (-(p + q)))) ^ 2 ≤ ∑ q : HI.Site L, lm q := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact (mul_le_mul (Finset.sum_le_sum fun q _ => l2 q) b1 b1' ll0).trans (by rw [mul_one])
  have i0 : 0 < 1 / Nn L := by positivity
  have i1 : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0, one_mul]; exact N1
  have v1 : v ≤ 1 / 16 := by have := pow_le_pow_left₀ hs.le hs1 4; rw [hv]; linarith [show ((1:ℝ)/2)^4 = 1/16 by norm_num]
  have t3 : 1 / Nn L * ∑ q : HI.Site L, lm q ≤ 2 * v^2 := by
    have := mul_le_mul_of_nonneg_left ll i0.le
    have e : 1 / Nn L * (1 + 2 * (s^32)^2 * Nn L) = 1 / Nn L + 2 * (s^32)^2 := by field_simp
    have a2 := pow_le_pow_left₀ (by positivity) a1 2
    rw [e] at this; nlinarith
  have e : Sp ρ lm p = ∑ q, lm q * sn ρ (nq n (p + q)) * sn ρ (bq n (-(p + q))) + 1 / Nn L * ∑ q, lm q * sn ρ (bq n (-(p + q))) + 1 / Nn L * ∑ q : HI.Site L, lm q := by
    unfold Sp; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ q, lm q * sn ρ (nq n (p + q)) * sn ρ (bq n (-(p + q))) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / Nn L * ∑ q, lm q * sn ρ (bq n (-(p + q))) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / Nn L * ∑ q : HI.Site L, lm q := ⟨_, rfl⟩
  have y2 : y^2 ≤ 2 * v^2 := by
    have h1 : y^2 ≤ (1 / Nn L)^2 * ∑ q : HI.Site L, lm q := by rw [hy, mul_pow]; exact mul_le_mul_of_nonneg_left t2 (sq_nonneg _)
    have h2 : (1 / Nn L)^2 * ∑ q : HI.Site L, lm q = 1 / Nn L * z := by rw [hz]; ring
    rw [h2] at h1; have : z ≤ 2 * v^2 := by rw [hz]; exact t3
    have := mul_le_mul_of_nonneg_left this i0.le; nlinarith [sq_nonneg v]
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z2 : z^2 ≤ v^2 := by
    have h1 : z ≤ v := by rw [← hz] at t3; nlinarith
    exact pow_le_pow_left₀ z0 h1 2
  rw [← hx] at t1; rw [← hx, ← hy, ← hz]
  have : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have vv := mul_nonneg (sq_nonneg v) G0
  nlinarith
/-- the lower threshold -/
def cc1 : ℝ := 0.0025
lemma cc1_eq : cc1 = 0.0025 := rfl
lemma cc1_pos : 0 < cc1 := by rw [cc1_eq]; norm_num
set_option maxHeartbeats 1000000 in
/-- the filter, (H43); input: the cut-off estimate `hS` of size `C/N` -/
lemma low_n {C : ℝ} (hC : 0 ≤ C) {ρ : Matrix n n ℂ} (st : IsState ρ) (hS : ∀ p : HI.Site L, opN (gP L n (lc cc1) * nq n p * gP L n (fun t => 1 - lo t)) ≤ C * (2 * (Nn L)⁻¹)) (hlo : (ex ρ (gP L n lo)).re ≤ ((Nn L)^4)⁻¹) :
    ∑ p : HI.Site L, sn ρ (gP L n (lc cc1) * nq n p) ^ 2 ≤ (18 + 8 * C^2) / Nn L := by
  have N0 := Nn_pos (L := L)
  have B1 := opN_b (n := n) (0 : HI.Site L)
  have a1 : ∀ p : HI.Site L, sn ρ (gP L n (lc cc1) * nq n p) ^ 2 ≤ 2 * sn ρ (nq n p * gP L n lo) ^ 2 + 2 * (C * (2 * (Nn L)⁻¹)) ^ 2 := fun p => by
    have e : gP L n (lc cc1) * nq n p = gP L n (lc cc1) * (nq n p * gP L n lo) + gP L n (lc cc1) * nq n p * gP L n (fun t => 1 - lo t) := by
      have : gP L n (fun t => 1 - lo t) = 1 - gP L n lo := by rw [← gP_one (L := L) (n := n), gP_fn (L := L) (fun _ => 1), gP_fn (L := L) lo, fnP_sub, gP_fn]
      rw [this]; noncomm_ring
    have o1 : opN (gP L n (lc cc1)) ≤ 1 := by rw [gP_fn]; exact fnP_le B1 zero_le_one fun t _ _ => by unfold lc; split_ifs <;> norm_num
    have o2 := hS p
    have k : sn ρ (gP L n (lc cc1) * nq n p) ≤ sn ρ (nq n p * gP L n lo) + C * (2 * (Nn L)⁻¹) := by
      nth_rewrite 1 [e]; exact (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) o1)) ((sn_le st _).trans o2))
    have := pow_le_pow_left₀ (sn_nn _) k 2
    nlinarith [sq_nonneg (sn ρ (nq n p * gP L n lo) - C * (2 * (Nn L)⁻¹))]
  have a2 : ∑ p : HI.Site L, sn ρ (nq n p * gP L n lo) ^ 2 ≤ 9 * ((Nn L)^4)⁻¹ := by
    have e : ∀ p : HI.Site L, nq n p * gP L n lo = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • (nx n x * gP L n lo) := fun p => by
      unfold nq; rw [smul_mul_assoc, Finset.sum_mul]; simp only [smul_mul_assoc]
    have k : sn ρ (gP L n lo) ^ 2 ≤ ((Nn L)^4)⁻¹ := by
      refine le_trans (le_of_eq ?_) hlo
      rw [sn_sq st, gP_fn, fnP_h, fnP_mul]; congr 2; congr 1; funext t; unfold lo; split_ifs <;> simp
    simp only [e]; rw [pars_b st fun x => nx n x * gP L n lo, inv_mul_le_iff₀ N0]
    refine (Finset.sum_le_sum (g := fun _ => 9 * ((Nn L)^4)⁻¹) fun x _ => (pow_le_pow_left₀ (sn_nn _) ((sn_mul st _ _).trans (mul_le_mul_of_nonneg_right (nx_le x) (sn_nn _))) 2).trans (by rw [mul_pow]; linarith)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_N]
  refine (Finset.sum_le_sum fun p _ => a1 p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_N]
  have n4 : ((Nn L)^4)⁻¹ ≤ 1 / Nn L := by rw [one_div]; exact inv_anti₀ N0 (le_self_pow₀ N1 (by norm_num))
  have : (18 + 8 * C^2) / Nn L = 18 * (1 / Nn L) + Nn L * (2 * (C * (2 * (Nn L)⁻¹)) ^ 2) := by field_simp; ring
  rw [this]; linarith
lemma Ap_sn {ρ : Matrix n n ℂ} (st : IsState ρ) (p : HI.Site L) : sn ρ (Ap n p) ≤ sn ρ (nq n p) + 1 / Nn L ∧ sn ρ ((bq n (0 : HI.Site L))ᴴ * nq n p) ≤ sn ρ (Ap n p) + 1 / Nn L := by
  have N0 := Nn_pos (L := L)
  have b := nq_bs (L := L) (n := n) p 0; rw [zero_sub] at b
  have k : ∀ z : ℂ, ‖z‖ = 1 → sn ρ (z • ((Nn L)⁻¹ : ℂ) • (bq n (-p))ᴴ) ≤ 1 / Nn L := fun z hz => by
    rw [sn_smul st, sn_smul st, hz, one_mul, nNi, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_bs _))
  have r0 := sn_nn (ρ := ρ) (nq n p)
  constructor
  · have e : (Ap n p : Matrix n n ℂ) = (bq n (0 : HI.Site L))ᴴ * nq n p + (1:ℂ) • ((Nn L)⁻¹ : ℂ) • (bq n (-p))ᴴ := by rw [one_smul, ← b]; unfold Ap brk; abel
    rw [e]; exact (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_of_le_one_left r0 (opN_bs (L := L) 0))) (k 1 norm_one))
  · have e : (bq n (0 : HI.Site L))ᴴ * nq n p = (Ap n p : Matrix n n ℂ) + (-1:ℂ) • ((Nn L)⁻¹ : ℂ) • (bq n (-p))ᴴ := by rw [neg_one_smul, ← b]; unfold Ap brk; abel
    rw [e]; exact (sn_add st _ _).trans (add_le_add le_rfl (k (-1) (by simp)))
set_option maxHeartbeats 2000000 in
/-- **(H42)**, one shell with the Green weight -/
theorem shell_A {cE : ℝ} (eb : EnB L n β cE) (hβ : Nn L ≤ β) {C1 C2 Cz K s ν : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCz : 1 ≤ Cz) (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s ≤ 1/2) {lm : HI.Site L → ℝ} (ct : Ct lm s) (F0 : ∀ p ∈ Sh L (s^4), FI L n β ν C1 lm p)
    (h2 : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32/2 < pinf q), (pinf q ^ 2)⁻¹ ≤ C2 * (s^2)⁻¹ * Nn L)
    (hh : HI.H24 (bs L n) (Hs L n) β K) (hz : (Nn L)^2 * sn (rG β (Hs L n)) (nt n ν (0 : HI.Site L)) ^ 2 ≤ Cz * (1 + Gs L (rG β (Hs L n)))) :
    ∑ p ∈ Sh L (s^4), sn (rG β (Hs L n)) (Ap n p) ^ 2 / kap2 p ≤ 200000000000 * (C1 * (cE + 2) * C2 * Cz + K) * (1 + Gs L (rG β (Hs L n))) * s := by
  have N0 := Nn_pos (L := L)
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have G0 := Gs0 (L := L) (rG β (Hs L n))
  have K1 : 0 < C1 * (cE + 2) := by have := eb.c1; positivity
  have ha : 0.02 ≤ (HI.gib β (Hs L n) (Pop (bs L n))).re := hh.2.1
  have hw := fun (u : ℝ) (u0 : 0 < u) (u1 : u ≤ 1/2) => h24_w hh u0 u1
  have om := fun p hp' hp => one_mode (L := L) (β := β) eb hβ (ν := ν) (lm := lm) (Cf := C1) ct.c0 ct.c1 hC1
    ha p (F0 p hp') hp (θ := s^3) (by positivity)
  set ρ := rG β (Hs L n) with hρ
  set G := Gs L ρ with hG
  have v0 : 0 < s^4 := by positivity
  by_cases ne : (Sh L (s^4)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]; positivity
  obtain ⟨p1, hp1⟩ := ne
  have hg : 1 / Nn L ≤ (s^4)^2 := by
    have h := (Finset.mem_filter.mp hp1).2
    have a : 0 < pinf p1 := by linarith
    exact (pinf_g a).trans (pow_le_pow_left₀ a.le h.2 2)
  have sub : Sh L (s^4) ⊆ Dk L (s^4) := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, h.2⟩
  have v1 : s^4 ≤ 1/2 := by have := pow_le_pow_left₀ hs.le hs1 4; linarith [show ((1:ℝ)/2)^4 ≤ 1/2 by norm_num]
  have v32 : s^32 ≤ s^4 / 4 := by
    have : s^32 = s^4 * s^28 := by ring
    have h2 : s^28 ≤ (1/2)^28 := pow_le_pow_left₀ hs.le hs1 28
    rw [this]; nlinarith [show ((1:ℝ)/2)^28 ≤ 1/4 by norm_num]
  have pt : ∀ p ∈ Sh L (s^4), sn ρ (Ap n p) ^ 2 ≤ 8000000 * (C1 * (cE + 2)) / Nn L * (s^3 * (1 + gp ρ ν lm p) + (pinf p + sn ρ (nq n p) + 1 / Nn L) / s^3) +
      (5000 * sn ρ (Rem lm p) ^ 2 + 300000 * (s^4)^2 * (1 + G) * sn ρ (bq n (-p))ᴴ ^ 2) := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    have o := om p hp (fun q hq e => by
      have : pinf q ≤ s^32 := by exact ct.c3 q hq
      have e' : pinf p = pinf q := by rw [show p = -q from eq_neg_of_add_eq_zero_left e, pinf_ng]
      linarith)
    have S := Sp_bd st ct hs hs1 hp hg
    have w := mul_le_mul_of_nonneg_right S (sq_nonneg (sn ρ (bq n (-p))ᴴ))
    have t : (sn ρ (Rem lm p) + Sp ρ lm p * sn ρ (bq n (-p))ᴴ) ^ 2 ≤ 2 * sn ρ (Rem lm p) ^ 2 + 2 * (Sp ρ lm p ^ 2 * sn ρ (bq n (-p))ᴴ ^ 2) := by
      rw [← mul_pow]; nlinarith [sq_nonneg (sn ρ (Rem lm p) - Sp ρ lm p * sn ρ (bq n (-p))ᴴ)]
    refine o.trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) N0.le) ?_) ?_)
    · exact add_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one (gp_nn ρ ν lm p))) (div_nonneg (add_nonneg (add_nonneg (pinf0 p) (sn_nn _)) (one_div_nonneg.mpr N0.le)) (by positivity))
    linarith
  have cd := Sh_card (L := L) v0
  have s1 := gp_shell (ρ := ρ) (ν := ν) ct hC2 hCz hs hs1 h2 hz hg
  have s2 : ∑ p ∈ Sh L (s^4), pinf p ≤ s^4 * ((s^4)^2 * Nn L) := by
    refine (Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left cd v0.le
  have s3 : ∑ p ∈ Sh L (s^4), sn ρ (nq n p) ≤ s^4 * ((s^4)^2 * Nn L) + 2 * s^4 * G := by
    have a : ∀ p ∈ Sh L (s^4), sn ρ (nq n p) ≤ s^4 + (s^4)⁻¹ * sn ρ (nq n p) ^ 2 := fun p _ => by
      have : s^4 + (s^4)⁻¹ * sn ρ (nq n p) ^ 2 - sn ρ (nq n p) = (s^4)⁻¹ * ((s^4 - sn ρ (nq n p) / 2)^2 + 3/4 * sn ρ (nq n p)^2) := by field_simp; ring
      have q : 0 ≤ (s^4)⁻¹ * ((s^4 - sn ρ (nq n p) / 2)^2 + 3/4 * sn ρ (nq n p)^2) := by positivity
      linarith
    refine (Finset.sum_le_sum a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm ((Sh L (s^4)).card : ℝ), ← Finset.mul_sum]
    have lm := (Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => sq_nonneg (sn ρ (nq n p))).trans (low_mass (L := L) ρ v0)
    have lm' := mul_le_mul_of_nonneg_left lm (inv_pos.mpr v0).le
    have e : (s^4)⁻¹ * (2 * (s^4)^2 * Gs L ρ) = 2 * s^4 * G := by rw [← hG]; field_simp
    rw [e] at lm'; exact add_le_add (mul_le_mul_of_nonneg_left cd v0.le) lm'
  have s4 : ∑ p ∈ Sh L (s^4), 1 / Nn L ≤ (s^4)^2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ N0]; exact cd
  have s5 : ∑ p ∈ Sh L (s^4), sn ρ (Rem lm p) ^ 2 ≤ 9 * (K * s^16) := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg _).trans ((Rem_shell st ct).trans (mul_le_mul_of_nonneg_left ((hw _ (by positivity) (by linarith)).trans (le_of_eq ?_)) (by norm_num)))
    rw [show s^32 = s^(2*16) by norm_num, rpow_s hs]
  have s6 : ∑ p ∈ Sh L (s^4), sn ρ (bq n (-p))ᴴ ^ 2 ≤ K * s^2 := by
    have e : ∑ p ∈ Sh L (s^4), sn ρ (bq n (-p))ᴴ ^ 2 ≤ ∑ q ∈ Dk L (s^4), sn ρ (bq n q)ᴴ ^ 2 := by
      unfold Sh Dk; rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (Equiv.neg _) (fun a => if 0 < pinf a ∧ pinf a ≤ s^4 then sn ρ (bq n a)ᴴ ^ 2 else 0)]
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [Equiv.neg_apply, pinf_ng]
      by_cases h : s^4 / 2 < pinf q ∧ pinf q ≤ s^4
      · rw [if_pos h, if_pos ⟨by linarith [h.1], h.2⟩]
      · rw [if_neg h]; split_ifs; exacts [sq_nonneg _, le_rfl]
    refine e.trans ((hw _ v0 v1).trans (le_of_eq ?_))
    rw [show s^4 = s^(2*2) by norm_num, rpow_s hs]
  have tot : ∑ p ∈ Sh L (s^4), sn ρ (Ap n p) ^ 2 ≤ 8000000 * (C1 * (cE + 2)) * (1004 * (C2 * Cz) * (1 + G) * s^9) + 345000 * K * (1 + G) * s^9 := by
    refine (Finset.sum_le_sum pt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (FH.HX.Pm.sh_num1 N1 hs hs1 G0 (one_le_mul_of_one_le_of_one_le hC2 hCz) K1.le hg (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact cd) (by rw [show 1000 * (C2 * Cz) = 1000 * C2 * Cz by ring]; exact s1) s2 s3 s4) ?_
    have x1 : 300000 * (s^4)^2 * (1 + G) * ∑ p ∈ Sh L (s^4), sn ρ (bq n (-p))ᴴ ^ 2 ≤ 300000 * (s^4)^2 * (1 + G) * (K * s^2) := mul_le_mul_of_nonneg_left s6 (by positivity)
    have x2 : s^10 ≤ s^9 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have x3 : s^16 ≤ s^9 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have x4 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 300000 * (1 + G) * K by positivity)
    have x5 := mul_le_mul_of_nonneg_left x3 (show 0 ≤ 45000 * K by positivity)
    have x6 : 0 ≤ 45000 * K * G * s^9 := by positivity
    have x7 : 300000 * (s^4)^2 * (1 + G) * (K * s^2) = 300000 * (1 + G) * K * s^10 := by ring
    rw [x7] at x1; linarith
  have kl : ∀ p ∈ Sh L (s^4), sn ρ (Ap n p) ^ 2 / kap2 p ≤ 16 / s^8 * sn ρ (Ap n p) ^ 2 := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    have k1 : s^8 / 16 ≤ kap2 p := by
      have := pow_le_pow_left₀ (by positivity) h.1.le 2; have k := kap2_lb p
      have e : (s^4/2)^2 = s^8 / 4 := by ring
      rw [e] at this; linarith
    have k0 : 0 < kap2 p := lt_of_lt_of_le (by positivity) k1
    rw [div_eq_mul_inv, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := inv_anti₀ (by positivity) k1; rwa [inv_div] at this
  refine (Finset.sum_le_sum kl).trans ?_
  rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans ?_
  have e : 16 / s^8 * (8000000 * (C1 * (cE + 2)) * (1004 * (C2 * Cz) * (1 + G) * s^9) + 345000 * K * (1 + G) * s^9) = 128512000000 * (C1 * (cE + 2) * C2 * Cz * (1 + G) * s) + 5520000 * (K * (1 + G) * s) := by field_simp; ring
  rw [e]
  have y1 : 0 ≤ C1 * (cE + 2) * C2 * Cz * (1 + G) * s := by positivity
  have y2 : 0 ≤ K * (1 + G) * s := by positivity
  linarith
/-- the first hypothesis of (H24) in terms of `gP` -/
lemma h24_lo {K : ℝ} (hh : HI.H24 (bs L n) (Hs L n) β K) : (ex (rG β (Hs L n)) (gP L n lo)).re ≤ ((Nn L)^4)⁻¹ := by
  have h := hh.1; rw [gib_rG] at h
  refine le_trans (le_of_eq ?_) h
  have e : gP L n lo = gP L n fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then (1:ℝ) else 0 := by
    rw [gP_fn, gP_fn]; refine fnP_ext (opN_b (L := L) (n := n) 0) fun t t0 _ => ?_
    · beta_reduce
      have : mOrd/4 = 0.005 := by unfold mOrd; norm_num
      unfold lo; rw [this]; by_cases k : t ≤ 0.005
      · rw [if_pos k, if_pos ⟨t0, k⟩]
      · rw [if_neg k, if_neg fun h => k h.2]
  rw [e]; unfold gP; congr 4; funext t; beta_reduce; by_cases k : 0 ≤ t ∧ t ≤ mOrd/4
  · rw [if_pos k, Complex.ofReal_one, if_pos k]
  · rw [if_neg k, Complex.ofReal_zero, if_neg k]
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.shell_A
#print axioms FH.HX.Pe.low_n
#print axioms FH.HX.Pe.h24_lo
