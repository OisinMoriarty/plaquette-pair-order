/-
FH.H_Slope: Lemma H.20 (the working text.md 2582) from the ladder of the pure model (H.18 without failures) and the named input
`Start_pure`, which is the first half of the text's proof: H.15 for `H_X` at `β ≍ N³`, the choice of an eigenvector as in H.19,
and bit reversal `k0 ↦ N - k0`.
-/
import FH.H_Chain

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HI

/-- Named input: for each sign of `μ` an eigenvector of small excess and large `⟨P⟩` whose charge is on the right side of `N/2`. -/
def Start_pure (m0 Ce : ℝ) (L1 : ℕ) : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ up : Bool,
  ∃ (ψ : Vec (Spin L)) (E : ℝ) (k0 : ℤ), ‖ψ‖ = 1 ∧ act (HX L) ψ = (E:ℂ) • ψ ∧ (∀ s, ψ s ≠ 0 → (occ s : ℤ) = k0) ∧
    0 ≤ E - EX L ∧ E - EX L ≤ Ce / (Nn L)^2 ∧ m0 ≤ (ev ψ (Pop (bS L))).re ∧
    (if up then Nn L / 2 ≤ (k0:ℝ) else (k0:ℝ) ≤ Nn L / 2)

lemma nS_diag (L : ℕ) [NeZero L] : nS L = diagonal fun s => ((occ s : ℝ) : ℂ) := by
  have one : ∀ x, (bS L x)ᴴ * bS L x = diagonal fun s : Spin L => if s x = true then (1:ℂ) else 0 := by
    intro x
    ext s s'
    rw [mul_apply]
    have ent : ∀ u v : Spin L, bS L x u v = if (∀ y, y ≠ x → u y = v y) ∧ u x = false ∧ v x = true then 1 else 0 := by
      intro u v; unfold bS
      by_cases h : (∀ y, y ≠ x → u y = v y) ∧ u x = false ∧ v x = true
      · rw [if_pos h]; unfold emb prodEmb
        refine Finset.prod_eq_one fun y _ => ?_
        by_cases hy : y = x
        · subst hy; simp [h.2.1, h.2.2]
        · simp only [if_neg hy, one_apply]; rw [if_pos (h.1 y hy)]
      · rw [if_neg h]; by_contra hne
        obtain ⟨h1, h2⟩ := emb_ne hne
        apply h; refine ⟨h2, ?_⟩
        by_contra h3; rw [if_neg h3] at h1; exact h1 rfl
    simp only [conjTranspose_apply, ent]
    by_cases hs : s = s'
    · subst hs
      rw [diagonal_apply_eq]
      by_cases hx : s x = true
      · rw [Finset.sum_eq_single (Function.update s x false)]
        · simp +contextual [hx, Function.update_of_ne]
        · intro u _ hu
          rw [if_neg, star_zero, zero_mul]
          rintro ⟨h1, h2, -⟩
          apply hu; funext y; by_cases hy : y = x
          · subst hy; simp [h2]
          · rw [Function.update_of_ne hy]; exact h1 y hy
        · simp
      · simp [hx]
    · rw [diagonal_apply_ne _ hs]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases h1 : (∀ y, y ≠ x → u y = s y) ∧ u x = false ∧ s x = true
      · by_cases h2 : (∀ y, y ≠ x → u y = s' y) ∧ u x = false ∧ s' x = true
        · exact absurd (funext fun y => by
            by_cases hy : y = x
            · subst hy; rw [h1.2.2, h2.2.2]
            · rw [← h1.1 y hy, h2.1 y hy]) hs
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  unfold nS; simp only [one]
  ext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases h : a = b
  · subst h; simp only [diagonal_apply_eq]; unfold occ; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  · simp [h]

/-- `e_X(μ) ≤ ⟨ζ,H_Xζ⟩ - μk` for a unit vector of charge `k` -/
lemma eX_le {L : ℕ} [NeZero L] (μ : ℝ) {ζ : Vec (Spin L)} {k : ℤ} (h1 : ‖ζ‖ = 1) (h2 : ∀ s, ζ s ≠ 0 → (occ s : ℤ) = k) :
    eX L μ ≤ (ev ζ (HX L)).re - μ * k := by
  have hn : act (nS L) ζ = ((k:ℝ):ℂ) • ζ := by
    rw [nS_diag]; ext s; rw [act_apply]
    rw [Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
    by_cases hz : ζ s = 0
    · simp [hz]
    · have : (occ s : ℝ) = k := by exact_mod_cast h2 s hz
      rw [this]; simp
  have := gs_le (HX L - (μ:ℂ) • nS L) ζ h1
  have e : ev ζ (HX L - (μ:ℂ) • nS L) = ev ζ (HX L) - ((μ * k : ℝ) : ℂ) := by
    unfold ev; rw [act_sub, act_smul, hn, inner_sub_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    push_cast; ring
  rw [e, Complex.sub_re, Complex.ofReal_re] at this; exact this

set_option maxHeartbeats 1000000 in
theorem H_20_of {m0 C1 C cm Ce : ℝ} {L1 : ℕ} (hC : 0 ≤ C) (hCe : 0 ≤ Ce ∧ Ce ≤ C1) (h18 : H_18_pure m0 C1 C cm)
    (hs : Start_pure m0 Ce L1) : ∃ c2 L2, H_20 c2 (2 * Ce + 3 * C + 1) L2 := by
  obtain ⟨hcm, h18⟩ := h18
  set c := min (cm / 2) (1 / (4 * C + 1)) with hc
  have hcp : 0 < c := lt_min (by positivity) (by positivity)
  have c1 : c ≤ cm / 2 := min_le_left _ _
  have c2 : c * (4 * C + 1) ≤ 1 := by
    have := min_le_right (cm/2) (1 / (4 * C + 1)); rw [← hc, le_div_iff₀ (by positivity)] at this; exact this
  refine ⟨c / 2, L1 + 4 + ⌈1 / cm⌉₊, by positivity, fun L nz hev hL μ hμ => ?_⟩
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hNL : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have hN : 0 < Nn L := by linarith
  have hN1 : 1 ≤ Nn L := by linarith
  have hcN : 1 ≤ cm * Nn L := by
    have h1 : 1 / cm ≤ (⌈1 / cm⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / cm⌉₊ : ℝ) ≤ L := by exact_mod_cast (by omega)
    have := (h1.trans h2).trans hNL
    rw [div_le_iff₀ hcm] at this; linarith
  obtain ⟨ψ, E, k0, u1, u2, u3, u4, u5, u6, u7⟩ := hs L nz hev (by omega) (decide (0 ≤ μ))
  have hex : E - EX L ≤ Ce := u5.trans (div_le_self hCe.1 (one_le_pow₀ hN1))
  obtain ⟨ζ, hζ⟩ := h18 L nz hev (by omega) ψ E k0 u1 u2 u3 (hex.trans hCe.2) u6
  set r := round (c * μ * Nn L)
  have hr := abs_le.mp (abs_sub_round (c * μ * Nn L))
  have hμ2 := abs_le.mp hμ
  have hcN0 : 0 < c * Nn L := by positivity
  have hrm : |(r:ℝ)| ≤ cm * Nn L := by
    have a1 : c * μ * Nn L ≤ c * Nn L := by nlinarith
    have a2 : -(c * Nn L) ≤ c * μ * Nn L := by nlinarith
    have a3 : c * Nn L ≤ cm / 2 * Nn L := mul_le_mul_of_nonneg_right c1 hN.le
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  obtain ⟨z1, z2, z3⟩ := hζ r hrm
  have key := eX_le μ z1 z2
  have h0 : eX L 0 = EX L := by unfold eX EX; simp
  have hk : μ * Nn L / 2 ≤ μ * k0 := by
    by_cases h : 0 ≤ μ
    · simp only [h, decide_true, if_true] at u7; nlinarith
    · simp only [h, decide_false, Bool.false_eq_true, if_false] at u7; push_neg at h; nlinarith
  have hmr : c * μ^2 * Nn L - 1 ≤ μ * r := by
    have : |μ * (c * μ * Nn L - r)| ≤ 1 := by
      rw [abs_mul]; have := abs_sub_round (c * μ * Nn L); 
      calc |μ| * |c * μ * Nn L - r| ≤ 1 * (1/2) := mul_le_mul hμ this (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    have := (abs_le.mp this).2
    linarith [show μ * (c * μ * Nn L - r) = c * μ^2 * Nn L - μ * r by ring]
  have hr2 : (r:ℝ)^2 ≤ 2 * (c * μ * Nn L)^2 + 1 := by
    have h1 : (c * μ * Nn L - r)^2 ≤ (1/2)^2 := sq_le_sq' (by linarith [hr.1]) (by linarith [hr.2])
    linarith [sq_nonneg (2 * (c * μ * Nn L) - r), show (r:ℝ)^2 = 2 * (c * μ * Nn L)^2 + 2 * (c * μ * Nn L - r)^2 - (2 * (c * μ * Nn L) - r)^2 by ring]
  have hsq : C * (1 + (r:ℝ)^2) / Nn L ≤ 2 * C + c / 2 * μ^2 * Nn L := by
    have a1 : C * (1 + (r:ℝ)^2) / Nn L ≤ C * (2 + 2 * (c * μ * Nn L)^2) / Nn L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) hN.le
    have a2 : 4 * C * c ≤ 1 := by nlinarith
    have a3 : (4 * C * c) * (c * μ^2 * Nn L / 2) ≤ 1 * (c * μ^2 * Nn L / 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
    have a4 : 2 * C / Nn L ≤ 2 * C := div_le_self (by positivity) hN1
    have a5 : C * (2 + 2 * (c * μ * Nn L)^2) / Nn L = 2 * C / Nn L + (4 * C * c) * (c * μ^2 * Nn L / 2) := by field_simp; ring
    linarith
  push_cast at key
  have e1 : c / 2 * μ^2 * Nn L = c * μ^2 * Nn L / 2 := by ring
  rw [h0]; rw [mul_add] at key; rw [e1] at hsq ⊢; linarith

#print axioms H_20_of
end FH.HI
