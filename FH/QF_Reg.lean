/-
FH.QF_Reg: **regular data read on arbitrary rectangles** (Lemma D.13.4). Items on a face with (R1) on all dyadic tiles: flux of any rectangle, and, with the planes near their ideal places, the total within `C(1 + r log)` of `v` times the area. No axioms, no `sorry`.
-/
import FH.QF_Planes
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
section reg
variable {ι : Type*} {s : Finset ι} {p q w : ι → ℝ} {A C : ℕ → ℝ} {J : ℕ} {ℓ K v r : ℝ} {D : ℕ → ℕ × ℕ → ℝ}
/-- items of a regular face -/
structure RI (s : Finset ι) (p q w : ι → ℝ) (A C : ℕ → ℝ) (J : ℕ) (ℓ K v r : ℝ) : Prop where
  gA : Gr A (2 ^ J) ℓ
  gC : Gr C (2 ^ J) ℓ
  hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A (2 ^ J)) ∧ C 0 ≤ q i ∧ q i < C (2 ^ J)
  K0 : 0 ≤ K
  hK : ∀ b < 2 ^ J, ∀ c < 2 ^ J, ∑ i ∈ tl s p q A C b c, |w i| ≤ K
  D : ∃ D : ℕ → ℕ × ℕ → ℝ, Addv D ∧ (∀ j ≤ J, ∀ k : ℕ × ℕ, k.1 < 2 ^ j → k.2 < 2 ^ j → |D j k| ≤ 4) ∧ ∀ b < 2 ^ J, ∀ c < 2 ^ J, ∑ i ∈ tl s p q A C b c, w i = D J (b, c) + v * r ^ 2
theorem RI.idx (h : RI s p q w A C J ℓ K v r) {b1 b2 c1 c2 : ℕ} (hb : b1 ≤ b2) (hb' : b2 ≤ 2 ^ J) (hc : c1 ≤ c2) (hc' : c2 ≤ 2 ^ J) :
    |∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, w i - v * r ^ 2 * ((b2 - b1 : ℕ) * (c2 - c1 : ℕ))| ≤ 4 + 16 * ((b2 - b1 : ℕ) + (c2 - c1 : ℕ)) := by
  obtain ⟨D, hD, h4, e⟩ := h.D
  have := quad hD h4 J le_rfl b1 b2 c1 c2 hb hb' hc hc'
  have e2 : ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, w i = ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, D J (b, c) + v * r ^ 2 * ((b2 - b1 : ℕ) * (c2 - c1 : ℕ)) := by
    rw [Finset.sum_congr rfl fun b h1 => Finset.sum_congr rfl fun c h2 => e b ((Finset.mem_Ico.1 h1).2.trans_le hb') c ((Finset.mem_Ico.1 h2).2.trans_le hc')]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  rw [e2, add_sub_cancel_right]; exact this
/-- **flux of a rectangle** -/
theorem RI.bd (h : RI s p q w A C J ℓ K v r) {α β γ δ : ℝ} (hab : α ≤ β) (hcd : γ ≤ δ) {n m : ℝ} (hn : (β - α) / ℓ + 2 ≤ n) (hm : (δ - γ) / ℓ + 2 ≤ m) :
    |∑ i ∈ rc s p q α β γ δ, w i| ≤ |v| * r ^ 2 * (n * m) + (16 + 2 * K) * (1 + n + m) := by
  refine rect_bd h.gA h.gC h.hp h.hK h.K0 (by positivity) (by norm_num) (fun b1 b2 c1 c2 h1 h2 h3 h4 => ?_) hab hcd hn hm
  have := h.idx h1 h2 h3 h4
  have e : |v * r ^ 2 * (((b2 - b1 : ℕ) : ℝ) * (c2 - c1 : ℕ))| = |v| * r ^ 2 * ((b2 - b1 : ℕ) * (c2 - c1 : ℕ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (show (0:ℝ) ≤ ((b2 - b1 : ℕ) : ℝ) * (c2 - c1 : ℕ) by positivity)]
  have t := abs_add_le (∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, w i - v * r ^ 2 * ((b2 - b1 : ℕ) * (c2 - c1 : ℕ))) (v * r ^ 2 * (((b2 - b1 : ℕ) : ℝ) * (c2 - c1 : ℕ)))
  rw [sub_add_cancel, e] at t
  linarith
theorem ix_app (hA : Gr A J ℓ) {e : ℝ} (r0 : 0 ≤ r) (h : ∀ b ≤ J, |A b - (A 0 + b * r)| ≤ e) {α : ℝ} (h1 : A 0 ≤ α) (h2 : α ≤ A J) : |A 0 + (ix A J α : ℕ) * r - α| ≤ e + r := by
  have il := ix_le A J α
  have a1 : α ≤ A (ix A J α) := by
    rcases il.lt_or_eq with h | h
    · by_contra hc; exact lt_irrefl _ ((ix_lt hA h).1 (not_le.1 hc))
    · rw [h]; exact h2
  have a2 := abs_le.1 (h _ il)
  rcases Nat.eq_zero_or_pos (ix A J α) with h0 | h0
  · rw [h0] at a1 a2 ⊢; simp only [Nat.cast_zero, zero_mul, add_zero] at a2 ⊢
    have : A 0 = α := le_antisymm h1 a1
    rw [this, sub_self, abs_zero]; have := (abs_nonneg _).trans (h 0 (Nat.zero_le _)); linarith
  · have b1 : A (ix A J α - 1) < α := (ix_lt hA (show ix A J α - 1 < J by omega)).2 (by omega)
    have b2 := abs_le.1 (h (ix A J α - 1) (by omega))
    rw [Nat.cast_sub h0] at b2; push_cast at b2
    rw [sub_mul, one_mul] at b2; rw [abs_le]; constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]
theorem ix_mono (hA : Gr A J ℓ) {α β : ℝ} (h : α ≤ β) : ix A J α ≤ ix A J β := by
  by_contra hc; have hc := not_le.1 hc
  have l := ix_le A J α
  have a := (ix_lt hA (show ix A J β < J by omega)).2 hc
  exact lt_irrefl _ ((ix_lt hA (show ix A J β < J by omega)).1 (a.trans_le h))
set_option maxHeartbeats 1000000 in
/-- **totals on a rectangle with (almost) exact area** -/
theorem RI.tot (h : RI s p q w A C J ℓ K v r) (r1 : 2 ≤ r) (hv : |v| ≤ 1) {e : ℝ} (hA : ∀ b ≤ 2 ^ J, |A b - (A 0 + b * r)| ≤ e) (hC : ∀ b ≤ 2 ^ J, |C b - (C 0 + b * r)| ≤ e)
    {α β γ δ : ℝ} (a1 : A 0 ≤ α) (a2 : α ≤ β) (a3 : β ≤ A (2 ^ J)) (c1 : C 0 ≤ γ) (c2 : γ ≤ δ) (c3 : δ ≤ C (2 ^ J)) :
    |∑ i ∈ rc s p q α β γ δ, w i - v * ((β - α) * (δ - γ))| ≤ (2 * e + 2 * r + 2 * K + 20) * ((β - α) + (δ - γ) + 2 * e + 2 * r + 2) := by
  have r0 : 0 ≤ r := by linarith
  have e0 : 0 ≤ e := (abs_nonneg _).trans (hA 0 (Nat.zero_le _))
  have k0 := h.K0
  have hi1 := ix_mono h.gA a2; have hi2 := ix_mono h.gC c2
  have x1 := abs_le.1 (ix_app h.gA r0 hA a1 (a2.trans a3)); have x2 := abs_le.1 (ix_app h.gA r0 hA (a1.trans a2) a3)
  have y1 := abs_le.1 (ix_app h.gC r0 hC c1 (c2.trans c3)); have y2 := abs_le.1 (ix_app h.gC r0 hC (c1.trans c2) c3)
  have R := rect h.gA h.gC h.hp h.hK h.K0 α β γ δ
  have I := h.idx hi1 (ix_le _ _ _) hi2 (ix_le _ _ _)
  set n : ℝ := ((ix A (2 ^ J) β - ix A (2 ^ J) α : ℕ) : ℝ) with hn
  set m : ℝ := ((ix C (2 ^ J) δ - ix C (2 ^ J) γ : ℕ) : ℝ) with hm
  have en : n = (ix A (2 ^ J) β : ℝ) - ix A (2 ^ J) α := by rw [hn, Nat.cast_sub hi1]
  have em : m = (ix C (2 ^ J) δ : ℝ) - ix C (2 ^ J) γ := by rw [hm, Nat.cast_sub hi2]
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  set X := β - α with hX; set Y := δ - γ with hY
  have X0 : 0 ≤ X := by rw [hX]; linarith
  have Y0 : 0 ≤ Y := by rw [hY]; linarith
  have en' : |n * r - X| ≤ 2 * e + 2 * r := by rw [en, sub_mul, abs_le]; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]
  have em' : |m * r - Y| ≤ 2 * e + 2 * r := by rw [em, sub_mul, abs_le]; constructor <;> linarith [y1.1, y1.2, y2.1, y2.2]
  set E := 2 * e + 2 * r with hE
  have E0 : 0 ≤ E := by positivity
  have a1 := abs_le.1 en'; have a2 := abs_le.1 em'
  have pr : |v * r ^ 2 * (n * m) - v * (X * Y)| ≤ E * (X + Y + E) := by
    have e1 : v * r ^ 2 * (n * m) - v * (X * Y) = v * ((n * r - X) * Y + (m * r - Y) * X + (n * r - X) * (m * r - Y)) := by ring
    rw [e1, abs_mul]
    have t1 := abs_add_le ((n * r - X) * Y + (m * r - Y) * X) ((n * r - X) * (m * r - Y))
    have t2 := abs_add_le ((n * r - X) * Y) ((m * r - Y) * X)
    rw [abs_mul, abs_mul, abs_of_nonneg X0, abs_of_nonneg Y0] at t2; rw [abs_mul] at t1
    have t3 : |n * r - X| * Y ≤ E * Y := by gcongr
    have t4 : |m * r - Y| * X ≤ E * X := by gcongr
    have t5 : |n * r - X| * |m * r - Y| ≤ E * E := by gcongr
    calc _ ≤ 1 * |(n * r - X) * Y + (m * r - Y) * X + (n * r - X) * (m * r - Y)| := by gcongr
      _ ≤ _ := by linarith
  have t1 := abs_add_le (∑ i ∈ rc s p q α β γ δ, w i - ∑ b ∈ Finset.Ico (ix A (2 ^ J) α) (ix A (2 ^ J) β), ∑ c ∈ Finset.Ico (ix C (2 ^ J) γ) (ix C (2 ^ J) δ), ∑ i ∈ tl s p q A C b c, w i)
    ((∑ b ∈ Finset.Ico (ix A (2 ^ J) α) (ix A (2 ^ J) β), ∑ c ∈ Finset.Ico (ix C (2 ^ J) γ) (ix C (2 ^ J) δ), ∑ i ∈ tl s p q A C b c, w i - v * r ^ 2 * (n * m)) + (v * r ^ 2 * (n * m) - v * (X * Y)))
  have t2 := abs_add_le (∑ b ∈ Finset.Ico (ix A (2 ^ J) α) (ix A (2 ^ J) β), ∑ c ∈ Finset.Ico (ix C (2 ^ J) γ) (ix C (2 ^ J) δ), ∑ i ∈ tl s p q A C b c, w i - v * r ^ 2 * (n * m)) (v * r ^ 2 * (n * m) - v * (X * Y))
  rw [sub_add_sub_cancel] at t2
  rw [show ∀ a b c : ℝ, a - b + (b - c + (c - v * (X * Y))) = a - v * (X * Y) by intros; ring, sub_add_sub_cancel] at t1
  have : (E + 2 * K + 20) * (X + Y + E + 2) = E * (X + Y + E) + 2 * E + 2 * K * (X + Y + E + 2) + 20 * (X + Y + E + 2) := by ring
  have nX' : n + m ≤ X + Y + E := by
    have q1 : n * r ≤ X + E := by linarith [a1.2]
    have q2 : m * r ≤ Y + E := by linarith [a2.2]
    nlinarith
  have k2 : K * (2 * (n + 1) + 2 * (m + 1)) ≤ 2 * K * (X + Y + E + 2) := by
    have : K * (n + m) ≤ K * (X + Y + E) := mul_le_mul_of_nonneg_left nX' k0
    linarith
  rw [show X + Y + 2 * e + 2 * r + 2 = X + Y + E + 2 by rw [hE]; ring, this]; linarith
end reg
end FH.QF
