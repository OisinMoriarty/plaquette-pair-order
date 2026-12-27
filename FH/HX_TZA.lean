/-
FH.HX_TZA: sums over one shell for Theorem H.16 of the pure model: `gp_shell` ((H39)), `Rem_shell` ((H38)), `Sp_bd`.
-/
import FH.HX_TZ

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
lemma rep_min (k : ZMod L) (m : ℤ) (h : (m : ZMod L) = k) : |(rep L k : ℝ)| ≤ |(m : ℝ)| := by
  have L0 : (0:ℤ) < L := by exact_mod_cast NeZero.pos L
  have e : (L:ℤ) ∣ m - rep L k := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, rep_cast, sub_self]
  obtain ⟨j, hj⟩ := e
  have b := rep_bd k
  have b' : 2 * |rep L k| ≤ L := by
    have h1 : (2:ℝ) * |(rep L k : ℝ)| ≤ L := b
    exact_mod_cast h1
  have : |rep L k| ≤ |m| := by
    by_cases j0 : j = 0
    · rw [j0, mul_zero] at hj; rw [show m = rep L k by omega]
    · have h1 : (L:ℤ) ≤ |(L:ℤ) * j| := by
        rw [abs_mul, abs_of_pos L0]; exact le_mul_of_one_le_right L0.le (Int.one_le_abs j0)
      rw [← hj] at h1; have := abs_sub m (rep L k); linarith
  exact_mod_cast this
lemma mom_tri (a b : ZMod L) : |mom L (a + b)| ≤ |mom L a| + |mom L b| := by
  have L0 : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have h := rep_min (a + b) (rep L a + rep L b) (by push_cast; rw [rep_cast, rep_cast])
  push_cast at h
  have k : ∀ c : ZMod L, |mom L c| = 2 * Real.pi / L * |(rep L c : ℝ)| := fun c => by
    unfold mom; rw [show 2 * Real.pi * (rep L c : ℝ) / L = 2 * Real.pi / L * (rep L c : ℝ) by ring, abs_mul, abs_of_pos (by have := Real.pi_pos; positivity)]
  rw [k, k, k, ← mul_add]; exact mul_le_mul_of_nonneg_left (h.trans (abs_add_le _ _)) (by have := Real.pi_pos; positivity)
lemma mom_ng (a : ZMod L) : |mom L (-a)| = |mom L a| := by
  have L0 : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have k : ∀ c : ZMod L, |mom L c| = 2 * Real.pi / L * |(rep L c : ℝ)| := fun c => by
    unfold mom; rw [show 2 * Real.pi * (rep L c : ℝ) / L = 2 * Real.pi / L * (rep L c : ℝ) by ring, abs_mul, abs_of_pos (by have := Real.pi_pos; positivity)]
  have h1 := rep_min (-a) (-rep L a) (by push_cast; rw [rep_cast])
  have h2 := rep_min a (-rep L (-a)) (by push_cast; rw [rep_cast, neg_neg])
  push_cast at h1 h2; rw [abs_neg] at h1 h2
  rw [k, k, le_antisymm h1 h2]
lemma pinf_tri (p q : HI.Site L) : pinf (p + q) ≤ pinf p + pinf q := by
  unfold pinf; refine max_le ?_ ?_
  · exact (mom_tri p.1 q.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (mom_tri p.2 q.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
lemma pinf_ng (p : HI.Site L) : pinf (-p) = pinf p := by
  unfold pinf; congr 1; exacts [mom_ng p.1, mom_ng p.2]

/-- the cutoff at scale `s³² = u⁸`, `u = s⁴` -/
def ls (s : ℝ) (q : HI.Site L) : ℝ := if pinf q ≤ s^32 then 1 else 0
lemma ls0 (s : ℝ) : ls s (0 : HI.Site L) = 1 := by unfold ls; rw [if_pos]; rw [(pinf_eq_zero _).mpr rfl]; positivity
lemma mk_le {lm : HI.Site L → ℝ} (h0 : ∀ q, 0 ≤ lm q) (h1 : ∀ q, lm q ≤ 1) (j : Bool) {q : HI.Site L} (hq : q ≠ 0) : ‖mk lm j q‖ ≤ 4 * (pinf q)⁻¹ := by
  have p0 := pinf_p hq; have k0 := kap2_p hq
  unfold mk; rw [if_neg hq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg k0.le, Real.norm_of_nonneg (by linarith [h1 q]), ← chi_e1]
  have a : ‖1 - Complex.exp (Complex.I * (pj q j : ℂ))‖ / kap2 q ≤ 4 * (pinf q)⁻¹ := by
    rw [div_le_iff₀ k0]; refine ((exp1 _).trans (pj_le q j)).trans ?_
    have := mul_le_mul_of_nonneg_left (kap2_lb q) (show 0 ≤ 4 * (pinf q)⁻¹ by positivity)
    refine le_trans (le_of_eq ?_) this; field_simp
  exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) k0.le) (by linarith [h0 q])).trans a
lemma mk_0 (lm : HI.Site L → ℝ) (j : Bool) : mk lm j 0 = 0 := by unfold mk; rw [if_pos rfl]
lemma Cf_ok {C1 : ℝ} (hC : ∑ q ∈ Finset.univ.erase (0 : HI.Site L), (pinf q)⁻¹ ≤ C1 * Nn L) {lm : HI.Site L → ℝ} (h0 : ∀ q, 0 ≤ lm q) (h1 : ∀ q, lm q ≤ 1) (j : Bool) : (Nn L)⁻¹ * ∑ q, ‖mk lm j q‖ ≤ 4 * C1 := by
  have N0 := Nn_pos (L := L)
  rw [inv_mul_le_iff₀ N0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), mk_0, norm_zero, zero_add]
  refine (Finset.sum_le_sum fun q hq => mk_le h0 h1 j (Finset.ne_of_mem_erase hq)).trans ?_
  rw [← Finset.mul_sum]; linarith
lemma gp_le (ρ : SOp L) (ν : ℝ) {lm : HI.Site L → ℝ} (h0 : ∀ q, 0 ≤ lm q) (h1 : ∀ q, lm q ≤ 1) (p : HI.Site L) :
    gp ρ ν lm p ≤ ∑ q ∈ Finset.univ.filter (fun q => q ≠ 0 ∧ lm q ≠ 1), 32 * (pinf q ^ 2)⁻¹ * sn ρ (nt ν (p + q)) ^ 2 := by
  unfold gp; rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
  split_ifs with h
  · have k : ∀ j, ‖mk lm j q‖^2 ≤ 16 * (pinf q ^ 2)⁻¹ := fun j => by
      have := pow_le_pow_left₀ (norm_nonneg _) (mk_le h0 h1 j h.1) 2; rw [mul_pow, inv_pow] at this; linarith
    rw [Fintype.sum_bool]
    have a := mul_le_mul_of_nonneg_right (k true) (sq_nonneg (sn ρ (nt ν (p + q)))); have b := mul_le_mul_of_nonneg_right (k false) (sq_nonneg (sn ρ (nt ν (p + q)))); linarith
  · have : ∀ j, mk lm j q = 0 := fun j => by
      by_cases z : q = 0
      · rw [z, mk_0]
      · have : lm q = 1 := by by_contra e; exact h ⟨z, e⟩
        unfold mk; rw [this]; simp
    simp only [this]; simp
/-- the Green sum -/
def Gs (ρ : SOp L) : ℝ := ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (nq p) ^ 2 / kap2 p
lemma Gs0 (ρ : SOp L) : 0 ≤ Gs ρ := Finset.sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (kap2_p (Finset.ne_of_mem_erase hp)).le
lemma gp_dl (ρ : SOp L) (ν : ℝ) : gp ρ ν dl 0 ≤ 64 * Gs ρ := by
  refine (gp_le ρ ν (fun q => by unfold dl; split_ifs <;> norm_num) (fun q => by unfold dl; split_ifs <;> norm_num) 0).trans ?_
  unfold Gs; rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.erase 0) (fun q hq => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).2.1, Finset.mem_univ _⟩) fun q _ _ => by positivity) (Finset.sum_le_sum fun q hq => ?_)
  have hq := Finset.ne_of_mem_erase hq
  rw [zero_add, nt_ne hq, div_eq_mul_inv]
  have : (pinf q ^ 2)⁻¹ ≤ 2 * (kap2 q)⁻¹ := by
    have := kap2_ub q; have k0 := kap2_p hq; have p0 := pinf_p hq
    rw [← div_eq_mul_inv, le_div_iff₀ k0, inv_mul_le_iff₀ (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_right this (sq_nonneg (sn ρ (nq q))); linarith
/-- mass of the density in a disk -/
lemma low_mass (ρ : SOp L) {v : ℝ} (hv : 0 < v) : ∑ k ∈ Dk L v, sn ρ (nq k) ^ 2 ≤ 2 * v^2 * Gs ρ := by
  unfold Gs; rw [Finset.mul_sum]
  have m : ∀ q ∈ Dk L v, q ≠ 0 := fun q hq e => by have := (Finset.mem_filter.mp hq).2.1; rw [e, (pinf_eq_zero _).mpr rfl] at this; exact lt_irrefl _ this
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => Finset.mem_erase.mpr ⟨m q hq, Finset.mem_univ _⟩) fun q hq _ => mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (kap2_p (Finset.ne_of_mem_erase hq)).le))
  have k0 := kap2_p (m q hq)
  have a : kap2 q ≤ 2 * v^2 := (kap2_ub q).trans (by have := pow_le_pow_left₀ (pinf0 q) (Finset.mem_filter.mp hq).2.2 2; linarith)
  rw [← mul_div_assoc, le_div_iff₀ k0, mul_comm]; exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
set_option maxHeartbeats 1000000 in
/-- **(H39)**, shell sum -/
lemma gp_shell {ρ : SOp L} {ν C2 Cz s : ℝ} (hC2 : 1 ≤ C2) (hCz : 1 ≤ Cz) (hs : 0 < s) (hs1 : s ≤ 1/2) (hk : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32 < pinf q), (pinf q ^ 2)⁻¹ ≤ C2 * (s^2)⁻¹ * Nn L)
    (hz : (Nn L)^2 * sn ρ (nt ν 0) ^ 2 ≤ Cz * (1 + Gs ρ)) (hg : 1 / Nn L ≤ (s^4)^2) :
    ∑ p ∈ Sh L (s^4), gp ρ ν (ls s) p ≤ 1000 * C2 * Cz * s^6 * (1 + Gs ρ) * Nn L := by
  classical
  have N0 := Nn_pos (L := L)
  have G0 := Gs0 ρ
  set v := s^4 with hv
  have v0 : 0 < v := by positivity
  let I : HI.Site L → ℝ := fun k => ∑ p ∈ Sh L v, if s^32 < pinf (k - p) then (pinf (k - p) ^ 2)⁻¹ else 0
  have step : ∑ p ∈ Sh L v, gp ρ ν (ls s) p ≤ ∑ k, 32 * sn ρ (nt ν k) ^ 2 * I k := by
    have a : ∀ p ∈ Sh L v, gp ρ ν (ls s) p ≤ ∑ k, 32 * sn ρ (nt ν k) ^ 2 * (if s^32 < pinf (k - p) then (pinf (k - p) ^ 2)⁻¹ else 0) := fun p _ => by
      refine (gp_le ρ ν (fun q => by unfold ls; split_ifs <;> norm_num) (fun q => by unfold ls; split_ifs <;> norm_num) p).trans ?_
      rw [← Equiv.sum_comp (Equiv.addLeft p), Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
      show _ ≤ 32 * sn ρ (nt ν (p + q)) ^ 2 * (if s^32 < pinf (p + q - p) then (pinf (p + q - p) ^ 2)⁻¹ else 0)
      rw [add_sub_cancel_left]
      by_cases h : s^32 < pinf q
      · rw [if_pos h]; split_ifs
        · exact le_of_eq (by ring)
        · positivity
      · rw [if_neg h, if_neg, mul_zero]; rintro ⟨_, h2⟩; apply h2; unfold ls; rw [if_pos (not_lt.mp h)]
    refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have I0 : ∀ k, 0 ≤ I k := fun k => Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  have I1 : ∀ k, I k ≤ C2 * (s^2)⁻¹ * Nn L := fun k => by
    refine le_trans ?_ hk
    refine (Finset.sum_le_univ_sum_of_nonneg fun p => by split_ifs <;> positivity).trans (le_of_eq ?_)
    rw [Finset.sum_filter]; exact Equiv.sum_comp (Equiv.subLeft k) (fun q => if s^32 < pinf q then (pinf q ^ 2)⁻¹ else 0)
  have I2 : ∀ k, 2 * v < pinf k → I k ≤ 8 * v^2 * Nn L * (kap2 k)⁻¹ := fun k hk2 => by
    have pk : 0 < pinf k := by linarith
    have k0 : k ≠ 0 := fun e => by rw [e, (pinf_eq_zero _).mpr rfl] at pk; exact lt_irrefl _ pk
    have b : ∀ p ∈ Sh L v, (if s^32 < pinf (k - p) then (pinf (k - p) ^ 2)⁻¹ else 0) ≤ 4 * (pinf k ^ 2)⁻¹ := fun p hp => by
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
  have rz : sn ρ (nt ν 0) ^ 2 ≤ Cz * (1 + Gs ρ) * v^2 := by
    have h1 : sn ρ (nt ν 0) ^ 2 ≤ Cz * (1 + Gs ρ) * (1 / Nn L) := by
      have : sn ρ (nt ν 0) ^ 2 ≤ Nn L * sn ρ (nt ν 0) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) N1
      rw [mul_one_div, le_div_iff₀ N0]
      have := mul_le_mul_of_nonneg_left this N0.le; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have low := low_mass ρ (v := 2 * v) (by positivity)
  have split : ∑ k, 32 * sn ρ (nt ν k) ^ 2 * I k ≤ 32 * sn ρ (nt ν 0) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) + (∑ k ∈ Dk L (2 * v), 32 * sn ρ (nq k) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) + ∑ k ∈ Finset.univ.erase 0, 32 * sn ρ (nq k) ^ 2 * (8 * v^2 * Nn L * (kap2 k)⁻¹)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L))]
    refine add_le_add (mul_le_mul_of_nonneg_left (I1 0) (by positivity)) ?_
    have : ∑ k ∈ Dk L (2 * v), 32 * sn ρ (nq k) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) = ∑ k ∈ Finset.univ.erase 0, if pinf k ≤ 2 * v then 32 * sn ρ (nq k) ^ 2 * (C2 * (s^2)⁻¹ * Nn L) else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q; simp only [Dk, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      refine and_congr_left fun _ => ⟨fun h e => by rw [e, (pinf_eq_zero _).mpr rfl] at h; exact lt_irrefl _ h, pinf_p⟩
    rw [this, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.ne_of_mem_erase hk; have q0 := kap2_p hk
    rw [nt_ne hk]; split_ifs with h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (I1 k) (by positivity)) (by positivity)
    · rw [zero_add]; exact mul_le_mul_of_nonneg_left (I2 k (not_le.mp h)) (by positivity)
  have e3 : ∑ k ∈ Finset.univ.erase 0, 32 * sn ρ (nq k) ^ 2 * (8 * v^2 * Nn L * (kap2 k)⁻¹) = 256 * v^2 * Nn L * Gs ρ := by
    unfold Gs; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring
  rw [e3, ← Finset.sum_mul, ← Finset.mul_sum] at split
  refine step.trans (split.trans ?_)
  have q1 : 0 ≤ C2 * (s^2)⁻¹ * Nn L := by positivity
  have x1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rz (show (0:ℝ) ≤ 32 by norm_num)) q1
  have x2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 32 by norm_num)) q1
  have vs : v^2 * (s^2)⁻¹ = s^6 := by rw [hv]; field_simp
  have vs2 : v^2 ≤ s^6 := by rw [hv, ← pow_mul]; exact pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
  have y1 : 32 * (Cz * (1 + Gs ρ) * v^2) * (C2 * (s^2)⁻¹ * Nn L) = 32 * C2 * Cz * s^6 * (1 + Gs ρ) * Nn L := by rw [← vs]; ring
  have y2 : 32 * (2 * (2 * v)^2 * Gs ρ) * (C2 * (s^2)⁻¹ * Nn L) = 256 * C2 * s^6 * Gs ρ * Nn L := by rw [← vs]; ring
  rw [y1] at x1; rw [y2] at x2
  have w : 0 ≤ s^6 * Gs ρ * Nn L := by positivity
  have w' : 0 ≤ s^6 * (1 + Gs ρ) * Nn L := by positivity
  have q6 : 0 ≤ s^6 * Nn L := by positivity
  have w2 : s^6 * Gs ρ * Nn L ≤ s^6 * (1 + Gs ρ) * Nn L := by nlinarith
  have cc : 1 ≤ C2 * Cz := one_le_mul_of_one_le_of_one_le hC2 hCz
  have c2 : C2 ≤ C2 * Cz := le_mul_of_one_le_right (by linarith) hCz
  have z1 : 256 * C2 * s^6 * Gs ρ * Nn L ≤ 256 * C2 * Cz * s^6 * (1 + Gs ρ) * Nn L := by
    have : C2 * (s^6 * Gs ρ * Nn L) ≤ C2 * Cz * (s^6 * (1 + Gs ρ) * Nn L) := mul_le_mul c2 w2 w (by positivity)
    linarith
  have z2 : 256 * v^2 * Nn L * Gs ρ ≤ 256 * C2 * Cz * s^6 * (1 + Gs ρ) * Nn L := by
    have a1 : v^2 * (Nn L * Gs ρ) ≤ s^6 * (Nn L * Gs ρ) := mul_le_mul_of_nonneg_right vs2 (by positivity)
    have a2 : 1 * (s^6 * Gs ρ * Nn L) ≤ C2 * Cz * (s^6 * (1 + Gs ρ) * Nn L) := mul_le_mul cc w2 w (by positivity)
    linarith
  have : 0 ≤ C2 * Cz * (s^6 * (1 + Gs ρ) * Nn L) := by positivity
  linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.gp_shell
#print axioms FH.HX.Pm.gp_dl
