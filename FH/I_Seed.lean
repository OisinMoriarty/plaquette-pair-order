/-
FH.I_Seed: Lemma I.11 from I.7, I.8, I.9 and Lemma I.12 from I.7, I.8, I.10 (the working text.md 2023-2044),
with (I18), (I19), positivity, parity and all size conditions checked.
-/
import FH.I_App
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HI

/-! ## trigonometry -/
lemma one_sub_cos_lb {x : ℝ} (hx : |x| ≤ 1) : 0.44 * x^2 ≤ 1 - Real.cos x := by
  have h := (abs_le.mp (Real.cos_bound hx)).2
  have h2 : |x|^4 ≤ x^2 := by
    have : |x|^4 = x^2 * x^2 := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs]; ring
    have h1 : x^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    rw [this]; nlinarith [sq_nonneg x]
  linarith [sq_nonneg x]
lemma sin_sq_le (x : ℝ) : Real.sin x ^ 2 ≤ x^2 := by
  have mono : Monotone (fun x : ℝ => x - Real.sin x) := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_sin) fun x => ?_
    have e : deriv (fun x : ℝ => x - Real.sin x) x = 1 - Real.cos x := ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).deriv
    rw [e]; linarith [Real.cos_le_one x]
  have pos : ∀ y : ℝ, 0 ≤ y → Real.sin y ^ 2 ≤ y^2 := by
    intro y hy
    have a := mono hy
    have b := mono (show -y ≤ 0 by linarith)
    simp only [Real.sin_zero, sub_zero] at a
    have c : -y ≤ Real.sin y := by
      by_cases h : y ≤ 1
      · have := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.two_le_pi]); linarith
      · linarith [Real.neg_one_le_sin y]
    nlinarith
  rcases le_total 0 x with h | h
  · exact pos x h
  · have := pos (-x) (by linarith); rwa [Real.sin_neg, neg_sq, neg_sq] at this
lemma one_sub_cos_ub (x : ℝ) : 1 - Real.cos x ≤ x^2 / 2 := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x/2)^2 := by
    have := Real.cos_sq' (x/2); have h2 := Real.cos_two_mul (x/2)
    rw [show 2 * (x/2) = x by ring] at h2; linarith
  have h2 : Real.sin (x/2)^2 ≤ (x/2)^2 := by
    exact sin_sq_le _
  rw [h1]; linarith
lemma pi_lt : Real.pi < 3.2 := by
  by_contra h
  push_neg at h
  have h1 : 0 ≤ Real.cos 1.6 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have h2 := (abs_le.mp (Real.cos_bound (x := 0.8) (by norm_num [abs_of_pos]))).2
  have h2' := (abs_le.mp (Real.cos_bound (x := 0.8) (by norm_num [abs_of_pos]))).1
  have h3 := Real.cos_two_mul 0.8
  rw [show (2:ℝ) * 0.8 = 1.6 by norm_num] at h3
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.8)] at h2 h2'
  norm_num at h2 h2' h3 h1
  nlinarith
/-- a weak form of `1 - cos x ≥ 2x²/π²` that is enough for (I18) -/
lemma jordan {x : ℝ} (hx : |x| ≤ Real.pi) : x^2 / 8 ≤ 1 - Real.cos x := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1.6 → y ≤ Real.pi/2 → y / 2 ≤ Real.sin y := by
    intro y h0 h1 hp
    have sm : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → 0.78 * z ≤ Real.sin z := by
      intro z z0 z1
      have h := (abs_le.mp (Real.sin_bound (x := z) (by rw [abs_of_nonneg z0]; exact z1))).1
      rw [abs_of_nonneg z0] at h
      have a : z^3 ≤ z := by nlinarith [mul_nonneg z0 z0, mul_nonneg z0 (sub_nonneg.mpr z1), mul_nonneg (mul_nonneg z0 (sub_nonneg.mpr z1)) z0]
      have b : z^4 ≤ z := by nlinarith [mul_nonneg z0 z0, mul_nonneg z0 (sub_nonneg.mpr z1), mul_nonneg (mul_nonneg z0 (sub_nonneg.mpr z1)) z0, mul_nonneg (mul_nonneg (mul_nonneg z0 (sub_nonneg.mpr z1)) z0) z0]
      linarith
    by_cases hy : y ≤ 1
    · linarith [sm y h0 hy]
    · push_neg at hy
      have h2 : Real.sin 1 ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hp hy.le
      have s5 := (abs_le.mp (Real.sin_bound (x := 0.5) (by norm_num [abs_of_pos]))).1
      have c5 := (abs_le.mp (Real.cos_bound (x := 0.5) (by norm_num [abs_of_pos]))).1
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5)] at s5 c5
      have h3 := Real.sin_two_mul 0.5
      rw [show (2:ℝ) * 0.5 = 1 by norm_num] at h3
      norm_num at s5 c5 h3
      have : (0.8:ℝ) ≤ Real.sin 1 := by norm_num; nlinarith
      linarith
  have h1 := key (|x|/2) (by positivity) (by linarith [pi_lt]) (by linarith)
  have h2 : Real.cos x = 1 - 2 * Real.sin (|x|/2)^2 := by
    rw [← Real.cos_abs x]
    have a := Real.cos_sq' (|x|/2); have b := Real.cos_two_mul (|x|/2)
    rw [show 2 * (|x|/2) = |x| by ring] at b; linarith
  have h3 : (|x|/2/2)^2 ≤ Real.sin (|x|/2)^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : |x|^2 = x^2 := sq_abs x
  rw [h2]; nlinarith

/-! ## momenta -/
section Mom
variable {L : ℕ} [NeZero L]
lemma rep_bd (k : ZMod L) : 2 * |(rep L k : ℝ)| ≤ L := by
  have h := ZMod.val_lt k
  have : 2 * |rep L k| ≤ (L:ℤ) := by
    unfold rep; split_ifs with h1
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h1
    · push_neg at h1; rw [abs_of_nonpos (by omega)]; omega
  exact_mod_cast this
lemma Lpos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
lemma pj_bd (q : Site L) (j : Bool) : |pj q j| ≤ Real.pi := by
  unfold pj mom
  have h1 := rep_bd (co q j)
  have h2 : (0:ℝ) < L := Lpos
  rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h2, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ h2]
  nlinarith [Real.pi_pos]
/-- `mom` modulo `2π` -/
lemma cos_congr {a b : ℝ} {m : ℤ} (h : a - b = 2 * Real.pi * m) : Real.cos a = Real.cos b := by
  rw [show a = b + m * (2 * Real.pi) by linarith, Real.cos_add_int_mul_two_pi]
lemma rep_mod (k : ZMod L) : ∃ m : ℤ, (k.val : ℝ) - rep L k = L * m := by
  unfold rep; split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by push_cast; ring⟩
lemma rep_cast (k : ZMod L) : ((rep L k : ℤ) : ZMod L) = k := by
  unfold rep; split_ifs <;> simp
lemma rep_neg (k : ZMod L) : ∃ m : ℤ, (rep L (-k) : ℝ) = -(rep L k) + L * m := by
  have : ((rep L (-k) + rep L k : ℤ) : ZMod L) = 0 := by push_cast; rw [rep_cast, rep_cast]; ring
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp this
  refine ⟨m, ?_⟩
  have h2 : ((rep L (-k) + rep L k : ℤ) : ℝ) = ((L * m : ℤ) : ℝ) := by rw [hm]
  push_cast at h2; linarith
lemma mom_mul (k : ZMod L) (m : ℤ) : mom L k * (L * m) = 2 * Real.pi * ((rep L k * m : ℤ) : ℝ) := by
  unfold mom; have : (L:ℝ) ≠ 0 := Lpos.ne'; push_cast; field_simp
/-- `p·y` with the representatives of `y` -/
def pr (q y : Site L) : ℝ := pj q false * rep L y.1 + pj q true * rep L y.2
lemma cos_pdot (q y : Site L) : Real.cos (pdot q y) = Real.cos (pr q y) := by
  obtain ⟨m, hm⟩ := rep_mod y.1
  obtain ⟨m', hm'⟩ := rep_mod y.2
  refine cos_congr (m := rep L q.1 * m + rep L q.2 * m') ?_
  have a := mom_mul q.1 m
  have b := mom_mul q.2 m'
  have : pdot q y - pr q y = mom L q.1 * (L * m) + mom L q.2 * (L * m') := by
    unfold pdot pr pj co; simp only [Bool.false_eq_true, if_false, if_true]; rw [← hm, ← hm']; ring
  rw [this, a, b]; push_cast; ring
lemma cos_perp (q y : Site L) : Real.cos (pdot q (perp y)) = Real.cos (-(pj q false * rep L y.2) + pj q true * rep L y.1) := by
  rw [cos_pdot]
  obtain ⟨m, hm⟩ := rep_neg y.2
  refine cos_congr (m := rep L q.1 * m) ?_
  have a := mom_mul q.1 m
  rw [← a]; unfold pr perp pj co; simp only [Bool.false_eq_true, if_false, if_true]; rw [hm]; ring
lemma cos_neg_mom (k : ZMod L) (r : ℤ) : Real.cos (mom L (-k) * r) = Real.cos (mom L k * r) := by
  obtain ⟨m, hm⟩ := rep_neg k
  rw [← Real.cos_neg (mom L k * r)]
  refine cos_congr (m := m * r) ?_
  unfold mom; rw [hm]; have : (L:ℝ) ≠ 0 := Lpos.ne'; push_cast; field_simp; ring
lemma gam_neg (q : Site L) : gam (-q) = gam q := by
  have h1 := cos_neg_mom q.1 1
  have h2 := cos_neg_mom q.2 1
  simp only [Int.cast_one, mul_one] at h1 h2
  unfold gam pj co; simp only [Bool.false_eq_true, if_false, if_true, Prod.fst_neg, Prod.snd_neg]; rw [h1, h2]
lemma pdot_neg (q y : Site L) : Real.cos (pdot (-q) y) = Real.cos (pdot q y) := by
  rw [← Real.cos_neg (pdot q y)]
  obtain ⟨m, hm⟩ := rep_neg q.1
  obtain ⟨m', hm'⟩ := rep_neg q.2
  refine cos_congr (m := m * y.1.val + m' * y.2.val) ?_
  unfold pdot pj co mom; simp only [Bool.false_eq_true, if_false, if_true, Prod.fst_neg, Prod.snd_neg]
  rw [hm, hm']; have : (L:ℝ) ≠ 0 := Lpos.ne'; push_cast; field_simp; ring
lemma pinf_neg_disk (q : Site L) {u : ℝ} (hu : u < Real.pi) : pinf (-q) ≤ u ↔ pinf q ≤ u := by
  have key : ∀ k : ZMod L, |mom L k| ≤ u → |mom L (-k)| ≤ u := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; simpa using hk
    -- `rep (-k) = - rep k` unless `k` is the half period
    have hv := ZMod.val_lt k
    have hn : (-k).val = L - k.val := by
      haveI : NeZero k := ⟨h0⟩
      exact ZMod.val_neg_of_ne_zero k
    by_cases h2 : 2 * k.val = L
    · exfalso
      have : mom L k = Real.pi := by
        unfold mom rep; rw [if_pos h2.le]
        have h3 : (2:ℝ) * k.val = L := by exact_mod_cast h2
        have : (L:ℝ) ≠ 0 := Lpos.ne'
        rw [div_eq_iff this, ← h3]; push_cast; ring
      rw [this, abs_of_pos Real.pi_pos] at hk; linarith
    · have : rep L (-k) = - rep L k := by
        have hk0 : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 ((ZMod.val_eq_zero k).mp h))
        unfold rep; rw [hn]; split_ifs <;> omega
      have h5 : mom L (-k) = - mom L k := by unfold mom; rw [this]; push_cast; ring
      rw [h5, abs_neg]; exact hk
  have imp : ∀ q : Site L, pinf q ≤ u → pinf (-q) ≤ u := by
    intro q h
    exact max_le (key q.1 ((le_max_left _ _).trans h)) (key q.2 ((le_max_right _ _).trans h))
  exact ⟨fun h => by simpa using imp _ h, imp q⟩
lemma dq_eq (q : Site L) : dq q = 2 * (1 - Real.cos (pj q false)) + 2 * (1 - Real.cos (pj q true)) := by
  unfold dq gam; ring
lemma gam_le (q : Site L) : gam q ≤ 1 := by unfold gam; linarith [Real.cos_le_one (pj q false), Real.cos_le_one (pj q true)]
lemma neg_gam_le (q : Site L) : -1 ≤ gam q := by unfold gam; linarith [Real.neg_one_le_cos (pj q false), Real.neg_one_le_cos (pj q true)]
lemma dq_quarter (q : Site L) : ((pj q false)^2 + (pj q true)^2) / 4 ≤ dq q := by
  rw [dq_eq]; linarith [jordan (pj_bd q false), jordan (pj_bd q true)]
lemma dq_pos {q : Site L} (hq : q ≠ 0) : 0 < dq q := by
  refine lt_of_lt_of_le ?_ (dq_quarter q)
  have h : 0 < pinf q := lt_of_le_of_ne (pinf_nonneg q) (fun h => hq ((pinf_eq_zero q).mp h.symm))
  rcases lt_max_iff.mp h with h | h <;> · have := sq_pos_of_pos h; rw [sq_abs] at this; positivity
lemma dq_disk {q : Site L} {u : ℝ} (hu : 0 < u) (h : u < pinf q) : u^2 / 4 ≤ dq q := by
  refine le_trans ?_ (dq_quarter q)
  have : ∀ a b : ℝ, u < |a| → u^2/4 ≤ (a^2 + b^2)/4 := by
    intro a b ha; have : u^2 ≤ a^2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ hu.le ha.le 2
    nlinarith [sq_nonneg b]
  rcases lt_max_iff.mp h with h | h
  · exact this _ _ h
  · rw [add_comm]; exact this _ _ h
end Mom

/-! ## scalar sums -/
lemma scal_mono {L : ℕ} [NeZero L] {G G' : Site L → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : ∀ q, G q ≤ G' q) :
    scal G s ≤ scal G' s := by
  unfold scal
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by unfold Nn; positivity)
  split_ifs
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h q) ?_) (Real.sqrt_nonneg _)
    nlinarith [neg_gam_le q]
  · exact le_rfl

/-- completing the square, last step of I.11 and I.12 -/
lemma square_step (e B : ℝ) (he : 0 ≤ e) : 3/8 - B^2/(5/2) ≤ 3/8 + 5/8 * e - B * Real.sqrt e := by
  have h := Real.sq_sqrt he
  have : 0 ≤ 5/8 * (Real.sqrt e - 4/5 * B)^2 := by positivity
  nlinarith

section Main
variable {L : ℕ} [NeZero L]
lemma vq_nonneg (h7 : I_7) (hev : Even L) (h4 : 4 ≤ L) {σ : SOp L} {δ : ℝ} (hσ : Symm σ) (hx : exc σ ≤ δ) (q : Site L) : 0 ≤ vq σ q := by
  have h1 := (h7 L _ hev h4 σ δ hσ hx).2.2.1 q
  have h2 := ex_self_nonneg hσ.st (bp (bS L) q)
  rw [h1] at h2
  have : 0 < 2 / Nn L := by unfold Nn; have := Lpos (L := L); positivity
  exact nonneg_of_mul_nonneg_right h2 this

lemma mass_vq (h7 : I_7) (hev : Even L) (h4 : 4 ≤ L) {σ : SOp L} {δ : ℝ} (hσ : Symm σ) (hx : exc σ ≤ δ)
    (S : Site L → Prop) [DecidablePred S] : massD (bS L) σ S = 2 / Nn L * ∑ q, if S q then vq σ q else 0 := by
  unfold massD; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · exact (h7 L _ hev h4 σ δ hσ hx).2.2.1 q
  · simp
end Main

/-- **Lemma I.11** from I.7, I.8, I.9. -/
theorem I_11_of (h7 : I_7) (h8 : I_8) (h9 : I_9) : I_11 := by
  intro L nz hev hL u hu hu13 σ hσ hx
  have hLR : (10:ℝ)^11 ≤ L := by exact_mod_cast hL
  have hN : (10:ℝ)^7 ≤ Nn L := by unfold Nn; nlinarith
  have hNp : 0 < Nn L := by linarith
  have h4 : 4 ≤ L := by omega
  have hup : u < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨i1, i2, i3, -, i5, -⟩ := h7 L nz hev h4 σ _ hσ hx
  have hv := vq_nonneg h7 hev h4 hσ hx
  have hu3 : 0 < u^3 := by positivity
  have hu3' : u^3 ≤ 1e-26 := by
    have : u^3 ≤ (1e-13)^3 := pow_le_pow_left₀ hu.le hu13 3
    norm_num at this ⊢; linarith
  classical
  let G : Site L → ℝ := fun q => if pinf q ≤ u then 0 else G9 q
  have g9 : ∀ q : Site L, 0 ≤ G9 q ∧ G9 q ≤ 1 := fun q => ⟨le_max_right _ _, max_le (by linarith [gam_le q]) (by norm_num)⟩
  have hG : ∀ q, 0 ≤ G q ∧ G q ≤ 2 := by
    intro q; simp only [G]; split_ifs
    · norm_num
    · exact ⟨(g9 q).1, by linarith [(g9 q).2]⟩
  obtain ⟨s0, s1, hs⟩ := h8 L nz hev hN σ (u^3) hσ hx hu3 hu3' G hG
    (by intro q; simp only [G, pinf_neg_disk q hup, G9, gam_neg])
    (by simp only [G]; rw [if_pos]; rw [(pinf_eq_zero _).mpr rfl]; exact hu.le)
    (by
      intro q hq
      simp only [G]; split_ifs with h
      · norm_num
      · push_neg at h
        have hd := dq_disk hu h
        rw [div_le_iff₀ (by linarith [dq_pos hq])]
        have : 10^6 * u^3 * G9 q ≤ 10^6 * u^3 * 1 := mul_le_mul_of_nonneg_left (g9 q).2 (by positivity)
        have h2 : u^3 ≤ 1e-13 * u^2 := by nlinarith [sq_nonneg u]
        norm_num at h2 ⊢; nlinarith [sq_nonneg u])
    0.885 (by norm_num)
  have hG9 := (scal_mono s0 s1 (fun q => show G q ≤ G9 q by simp only [G]; split_ifs <;> [exact (g9 q).1; exact le_rfl])).trans
    (h9 L nz hev (by omega) _ s0 s1)
  have h20 := hs hG9
  have he : 0 ≤ eσ σ := by linarith
  -- affine function split over the disk
  have hsplit : 3/8 + 5/8 * eσ σ ≤ 2 * mDisk (bS L) σ u + 4 / Nn L * ∑ q, G q * vq σ q := by
    unfold mDisk; rw [mass_vq h7 hev h4 hσ hx, ← i2, ← mul_one (3/8:ℝ)]
    conv_lhs => rw [← i1]
    have : ∑ q, (3/8 + 5/8 * gam q) * vq σ q ≤ ∑ q, ((if pinf q ≤ u then vq σ q else 0) + G q * vq σ q) := by
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [G]; split_ifs
      · have := mul_le_mul_of_nonneg_right (show 3/8 + 5/8 * gam q ≤ 1 by linarith [gam_le q]) (hv q); linarith
      · have := mul_le_mul_of_nonneg_right (show 3/8 + 5/8 * gam q ≤ G9 q from le_max_left _ _) (hv q); linarith
    have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 / Nn L by positivity)
    have e1 : ∑ q, (3/8 + 5/8 * gam q) * vq σ q = 3/8 * ∑ q, vq σ q + 5/8 * ∑ q, gam q * vq σ q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, Finset.sum_add_distrib] at h2
    have e2 : 2 * (2 / Nn L * ∑ q, (if pinf q ≤ u then vq σ q else 0)) = 4 / Nn L * ∑ q, (if pinf q ≤ u then vq σ q else 0) := by ring
    rw [e2]; linarith
  have hsq := square_step (eσ σ) 0.885 he
  norm_num at hsq h20 hsplit ⊢; linarith

lemma Zy_le {L : ℕ} (y q : Site L) : Zy y q ≤ 1 := by unfold Zy; linarith [Real.cos_le_one (pdot q y), Real.cos_le_one (pdot q (perp y))]
lemma neg_Zy_le {L : ℕ} (y q : Site L) : -1 ≤ Zy y q := by unfold Zy; linarith [Real.neg_one_le_cos (pdot q y), Real.neg_one_le_cos (pdot q (perp y))]
lemma Gy_range {L : ℕ} [NeZero L] (y q : Site L) : 0 ≤ Gy y q ∧ Gy y q ≤ 2 ∧ Gy y q ≤ 1 - Zy y q := by
  have a := gam_le q; have b := Zy_le y q; have c := neg_Zy_le y q
  exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num), max_le (by linarith) (by linarith)⟩
lemma Gy_neg {L : ℕ} [NeZero L] (y q : Site L) : Gy y (-q) = Gy y q := by unfold Gy Zy; rw [gam_neg, pdot_neg, pdot_neg]
lemma pj_zero {L : ℕ} [NeZero L] (j : Bool) : pj (0 : Site L) j = 0 := by unfold pj; rw [mom_eq_zero]; cases j <;> rfl
lemma Gy_zero {L : ℕ} [NeZero L] (y : Site L) : Gy y 0 = 0 := by
  unfold Gy Zy gam pdot; simp only [pj_zero]; norm_num
/-- `1 - Z_y ≤ ½ R² |q|²` -/
lemma one_sub_Zy {L : ℕ} [NeZero L] (y q : Site L) : 1 - Zy y q ≤ (dinf y : ℝ)^2 * ((pj q false)^2 + (pj q true)^2) / 2 := by
  have a := one_sub_cos_ub (pr q y)
  have b := one_sub_cos_ub (-(pj q false * rep L y.2) + pj q true * rep L y.1)
  unfold Zy; rw [cos_perp, cos_pdot]
  have r1 : (rep L y.1 : ℝ)^2 ≤ (dinf y : ℝ)^2 := by
    have : ((rep L y.1).natAbs : ℝ) ≤ dinf y := by exact_mod_cast le_max_left _ _
    rw [Nat.cast_natAbs, Int.cast_abs] at this; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have r2 : (rep L y.2 : ℝ)^2 ≤ (dinf y : ℝ)^2 := by
    have : ((rep L y.2).natAbs : ℝ) ≤ dinf y := by exact_mod_cast le_max_right _ _
    rw [Nat.cast_natAbs, Int.cast_abs] at this; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have e : (pr q y)^2 + (-(pj q false * rep L y.2) + pj q true * rep L y.1)^2
      = ((pj q false)^2 + (pj q true)^2) * ((rep L y.1 : ℝ)^2 + (rep L y.2 : ℝ)^2) := by unfold pr; ring
  have h2 : ((pj q false)^2 + (pj q true)^2) * ((rep L y.1 : ℝ)^2 + (rep L y.2 : ℝ)^2)
      ≤ ((pj q false)^2 + (pj q true)^2) * (2 * (dinf y : ℝ)^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Lemma I.12** from I.7, I.8, I.10. -/
theorem I_12_of (h7 : I_7) (h8 : I_8) (h10 : I_10) : I_12 := by
  intro L nz hev σ δ y hσ hx hy hL hR
  have hLR : (10:ℝ)^18 ≤ L := by exact_mod_cast hL
  have hN : (10:ℝ)^7 ≤ Nn L := by unfold Nn; nlinarith
  have hNp : 0 < Nn L := by linarith
  have h4 : 4 ≤ L := by omega
  obtain ⟨i1, i2, i3, -, i5, -, -, i8⟩ := h7 L nz hev h4 σ _ hσ hx
  have hv := vq_nonneg h7 hev h4 hσ hx
  have hread : 3/8 + 5/8 * eσ σ - 4 / Nn L * ∑ q, Gy y q * vq σ q ≤ 2 * (ex σ ((bS L 0)ᴴ * bS L y)).re := by
    rw [i8 y hy, ← i2, ← mul_one (3/8:ℝ)]
    conv_lhs => rw [← i1]
    have : ∑ q, (3/8 + 5/8 * gam q - Gy y q) * vq σ q ≤ ∑ q, Zy y q * vq σ q := by
      refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (hv q)
      have : 3/8 + 5/8 * gam q - Zy y q ≤ Gy y q := le_max_left _ _
      linarith
    have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 / Nn L by positivity)
    have e1 : ∑ q, (3/8 + 5/8 * gam q - Gy y q) * vq σ q
        = 3/8 * ∑ q, vq σ q + 5/8 * ∑ q, gam q * vq σ q - ∑ q, Gy y q * vq σ q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1] at h2; linarith
  constructor
  · intro hδ hδ' hRδ
    obtain ⟨s0, s1, hs⟩ := h8 L nz hev hN σ δ hσ hx hδ hδ' (Gy y) (fun q => ⟨(Gy_range y q).1, (Gy_range y q).2.1⟩)
      (Gy_neg y) (Gy_zero y) (by
        intro q hq
        have hd := dq_pos hq
        have hd4 := dq_quarter q
        rw [div_le_iff₀ (by linarith)]
        have a := (Gy_range y q).2.2.trans (one_sub_Zy y q)
        have hR2 : δ * (dinf y : ℝ)^2 ≤ 1e-12 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRδ 2
          rw [div_pow, Real.sq_sqrt hδ.le, le_div_iff₀ hδ] at h1
          norm_num at h1 ⊢; linarith
        have h2 : 10^6 * δ * Gy y q ≤ 10^6 * δ * ((dinf y : ℝ)^2 * (4 * dq q) / 2) := by
          refine mul_le_mul_of_nonneg_left (a.trans ?_) (by positivity)
          have := mul_le_mul_of_nonneg_left (show (pj q false)^2 + (pj q true)^2 ≤ 4 * dq q by linarith) (sq_nonneg (dinf y : ℝ))
          linarith
        have h3 : 10^6 * δ * ((dinf y : ℝ)^2 * (4 * dq q) / 2) = 2 * 10^6 * dq q * (δ * (dinf y : ℝ)^2) := by ring
        rw [h3] at h2
        have h4 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 2 * 10^6 * dq q by positivity)
        norm_num at h4 h2 ⊢; linarith) 0.9321 (by norm_num)
    have h20 := hs (h10 L nz hev y hy hL hR _ s0 s1)
    have hsq := square_step (eσ σ) 0.9321 (by linarith)
    norm_num at hsq h20 hread ⊢; linarith
  · intro u hu hu13 hδu
    have hx' : exc σ ≤ u^3 := hx.trans hδu
    have hup : u < Real.pi := by linarith [Real.two_le_pi]
    have hu3 : 0 < u^3 := by positivity
    have hu3' : u^3 ≤ 1e-26 := by
      have : u^3 ≤ (1e-13)^3 := pow_le_pow_left₀ hu.le hu13 3
      norm_num at this ⊢; linarith
    have i5' := (h7 L nz hev h4 σ _ hσ hx').2.2.2.2.1
    classical
    let G : Site L → ℝ := fun q => if pinf q ≤ u then 0 else Gy y q
    have hG : ∀ q, 0 ≤ G q ∧ G q ≤ 2 := by
      intro q; simp only [G]; split_ifs
      · norm_num
      · exact ⟨(Gy_range y q).1, (Gy_range y q).2.1⟩
    obtain ⟨s0, s1, hs⟩ := h8 L nz hev hN σ (u^3) hσ hx' hu3 hu3' G hG
      (by intro q; simp only [G, pinf_neg_disk q hup, Gy_neg])
      (by simp only [G, Gy_zero, ite_self])
      (by
        intro q hq
        simp only [G]; split_ifs with h
        · norm_num
        · push_neg at h
          have hd := dq_disk hu h
          rw [div_le_iff₀ (by linarith [dq_pos hq])]
          have : 10^6 * u^3 * Gy y q ≤ 10^6 * u^3 * 2 := mul_le_mul_of_nonneg_left (Gy_range y q).2.1 (by positivity)
          have h2 : u^3 ≤ 1e-13 * u^2 := by nlinarith [sq_nonneg u]
          norm_num at h2 ⊢; nlinarith [sq_nonneg u]) 0.9321 (by norm_num)
    have h20 := hs ((scal_mono s0 s1 (fun q => show G q ≤ Gy y q by
      simp only [G]; split_ifs <;> [exact (Gy_range y q).1; exact le_rfl])).trans (h10 L nz hev y hy hL hR _ s0 s1))
    have hsq := square_step (eσ σ) 0.9321 (by linarith)
    have hcut : 4 / Nn L * ∑ q, Gy y q * vq σ q ≤ 4 / Nn L * ∑ q, G q * vq σ q + 4 * mPunct (bS L) σ u := by
      unfold mPunct; rw [mass_vq h7 hev h4 hσ hx]
      have : ∑ q, Gy y q * vq σ q ≤ ∑ q, (G q * vq σ q + 2 * (if 0 < pinf q ∧ pinf q ≤ u then vq σ q else 0)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases h : pinf q ≤ u
        · simp only [G, if_pos h, zero_mul, zero_add]
          by_cases h0 : 0 < pinf q
          · rw [if_pos ⟨h0, h⟩]; exact mul_le_mul_of_nonneg_right (Gy_range y q).2.1 (hv q)
          · have : q = 0 := (pinf_eq_zero q).mp (le_antisymm (not_lt.mp h0) (pinf_nonneg q))
            subst this; rw [if_neg (fun h => h0 h.1), Gy_zero]; simp
        · simp only [G, if_neg h, if_neg (fun h' => h (And.right h')), mul_zero, add_zero]; exact le_rfl
      have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 / Nn L by positivity)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at h2
      have e : 4 * (2 / Nn L * ∑ q, (if 0 < pinf q ∧ pinf q ≤ u then vq σ q else 0))
          = 4 / Nn L * (2 * ∑ q, (if 0 < pinf q ∧ pinf q ≤ u then vq σ q else 0)) := by ring
      rw [e]; exact h2
    norm_num at hsq h20 hread hcut ⊢; linarith

#print axioms I_11_of
#print axioms I_12_of
end FH.HI
