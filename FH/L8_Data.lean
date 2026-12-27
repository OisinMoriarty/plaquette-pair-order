/-
Choosing the integer and dyadic data for one regular subdivision. The splitting of each face is as in Q_Data, with the improved centred error.
-/
import FH.L8_Center
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

theorem bounded_data (h : Big Q) (hr : Rok Q lam) (hB : 0 < P.B) (hs : 2 * (P.B : ℝ) ≤ Q.s)
    (reg : Regular Pal P Q lam a) {A : ℝ} (ha : ∀ g, |a g| ≤ A) (J : ℕ) :
    ∃ f N M u Y, Dat P Q lam J f N M u Y ∧ ∀ e, |u e| ≤ A + 193 / (Q.s / 2) ^ 2 := by
  classical
  have s0 : 0 < Q.s := by
    have : (0:ℝ) < P.B := by exact_mod_cast hB
    linarith
  have hw : 0 < (Q.s / 2) ^ 2 := by positivity
  obtain ⟨f, f1, res'⟩ := balance h hr hB hs reg ha
  let a : E12 → ℝ := refFlow P Q
  let u : E12 → ℝ := fun e => ((f e : ℝ) - a e) / (Q.s / 2) ^ 2
  let rf : ℕ → ℕ × ℕ → ℝ := fun j _ => (Q.s / 2 / 2 ^ j) ^ 2
  have hrf : ∀ j k, rf j k = ∑ c, rf (j + 1) (kid k c) := fun j k => by
    simp only [rf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rw [pow_succ (2 : ℝ) j]; have : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp; try norm_num
    try ring
  have le4 : ∀ {N : ℕ → ℕ × ℕ → ℤ} {x : ℝ} {g : ℕ → ℕ × ℕ → ℝ}, (∀ j k, 1 ≤ j → k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 2) → |(N 0 (0, 0) : ℝ) - g 0 (0, 0)| ≤ 4 →
      ∀ j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 4 := fun h h0 j k h1 h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨a, b⟩ := k; simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2; exact h0
    · exact (h j k hj h1 h2).trans (by norm_num)
  have uu : ∀ e, u e * (Q.s / 2) ^ 2 = f e - a e := fun e => div_mul_cancel₀ _ hw.ne'
  have exN : ∀ e : LE, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (lE e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - u (lE e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    have ae : a (lE e) = 0 := by
      simp only [a, refFlow]; rw [if_neg]; unfold lE dE; simp only; split_ifs <;> decide
    have h0 : |((f (lE e) : ℤ) : ℝ) - 0 * (0 : ℝ) - u (lE e) * rf 0 (0, 0)| ≤ 4 := by
      simp only [rf, pow_zero, div_one]; rw [uu, ae]; simp
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 0 (u (lE e)) (fun _ _ => 0) rf (fun _ _ => by simp) hrf (f (lE e)) h0
    refine ⟨N, n1, n2, le4 (x := 0) (fun j k a b c => by have := n3 j k a b c; simp only [zero_mul, sub_zero] at this; exact this) ?_⟩
    rw [n1]; simpa [rf] using h0
  have exM : ∀ e : Fin 2 × Fin 2, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (2, e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - P.ν * (mR Q j (e, k)).card - u (2, e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    let act : ℕ → ℕ × ℕ → ℝ := fun j k => (mR Q j (e, k)).card
    have hact : ∀ j k, act j k = ∑ c, act (j + 1) (kid k c) := fun j k => by
      have := siteSum_kids (ch_lat h (e.1, e.2, 0)) (fun _ => 1) .tlo j k
      simpa [siteSum, act, mR] using this
    have h0 : |((f (2, e) : ℤ) : ℝ) - P.ν * act 0 (0, 0) - u (2, e) * rf 0 (0, 0)| ≤ 4 := by
      have : act 0 (0, 0) = (ch Q (e.1, e.2, 0)).sites.card := by simp only [act, mR]; rw [root_sites h _ _ rfl]
      simp only [rf, pow_zero, div_one]; rw [uu, this]; simp [a, refFlow]
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 P.ν (u (2, e)) act rf hact hrf (f (2, e)) h0
    refine ⟨N, n1, n2, fun j k a b => ?_⟩
    have := le4 (x := 0) (N := N) (g := fun j k => P.ν * act j k + u (2, e) * rf j k) (fun j k a b c => by have := n3 j k a b c; rwa [sub_sub] at this) (by rw [n1, ← sub_sub]; exact h0) j k a b
    rwa [← sub_sub] at this
  choose N n1 n2 n3 using exN
  choose M m1 m2 m3 using exM
  let Y := A * (Q.s / 2) ^ 2 + 193
  have a0 : 0 ≤ A := (abs_nonneg _).trans (ha .x1lo)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have upper : ∀ e, |u e| ≤ Y / (Q.s / 2) ^ 2 := fun e => by
    simp only [u]; rw [abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right (res' e) hw.le
  refine ⟨f, N, M, u, Y, ⟨f1, n2, m2, n1, m1, n3, m3, fun e => ?_⟩, fun e => ?_⟩
  · exact (upper e).trans (div_le_div_of_nonneg_right (by linarith) hw.le)
  · have u1 := upper e
    rw [show Y / (Q.s / 2) ^ 2 = A + 193 / (Q.s / 2) ^ 2 by
      unfold Y; rw [add_div, mul_div_cancel_right₀ _ hw.ne']] at u1
    exact u1

theorem anchor_step {x s : ℝ} (hs : 0 < s) :
    x + 300 / s ^ 2 + 193 / (s / 2) ^ 2 ≤ x + 300 / (s / 2) ^ 2 := by
  field_simp
  linarith

theorem small_step {x s : ℝ} (hx : x ≤ 1 / 128) (h8 : 8192 ≤ s) :
    x + 300 / s ^ 2 ≤ 1 / 64 := by
  have h1 : (300:ℝ) / s ^ 2 ≤ 1 / 128 := by
    have : 0 < s := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith
end FH.L8
