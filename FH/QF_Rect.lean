/-
FH.QF_Rect: **Lemma D.13.4, counting part**: a rectangle in any position against the elementary tiles of another grid. `rect`: the sum of weights over the rectangle and over the elementary tiles whose lower corner is in it differ by
at most (content of a tile) x (tiles on the boundary). `quad`: a family of numbers on dyadic tiles, each at most 4, has sums at most `4 + 16 (sides)` over index rectangles. `mix`: rounding of a two-dimensional prefix sum.
No axioms, no `sorry`.
-/
import FH.Q_Flux
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.QG FH.Fin
/-- planes with distance at least `l` -/
structure Gr (A : ℕ → ℝ) (N : ℕ) (l : ℝ) : Prop where
  pos : 0 < l
  gap : ∀ k < N, A k + l ≤ A (k + 1)
variable {A C : ℕ → ℝ} {N M : ℕ} {l : ℝ}
theorem Gr.dist (h : Gr A N l) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) : A a + (b - a : ℕ) * l ≤ A b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := ih (by omega); have := h.gap n (by omega)
    rw [Nat.succ_sub hn]; push_cast; linarith
theorem Gr.mono (h : Gr A N l) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) : A a ≤ A b := by
  have := h.dist hab hb; have := h.pos; have : (0:ℝ) ≤ (b - a : ℕ) * l := by positivity
  linarith
theorem Gr.lt (h : Gr A N l) {a b : ℕ} (hab : a < b) (hb : b ≤ N) : A a < A b := by
  have := h.gap a (by omega); have := h.mono (Nat.succ_le_of_lt hab) hb; have := h.pos
  simp only [Nat.succ_eq_add_one] at *; linarith
open Classical in
/-- first plane at or above `α` (at most `N`) -/
def ix (A : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℕ := Nat.find (p := fun b => N ≤ b ∨ α ≤ A b) ⟨N, Or.inl le_rfl⟩
theorem ix_le (A : ℕ → ℝ) (N : ℕ) (α : ℝ) : ix A N α ≤ N := by classical exact Nat.find_min' _ (Or.inl le_rfl)
theorem ix_lt (h : Gr A N l) {α : ℝ} {b : ℕ} (hb : b < N) : A b < α ↔ b < ix A N α := by
  classical
  constructor
  · intro h1; by_contra h2; push_neg at h2
    have := Nat.find_spec (p := fun b => N ≤ b ∨ α ≤ A b) ⟨N, Or.inl le_rfl⟩
    rcases this with h3 | h3
    · change N ≤ ix A N α at h3; omega
    · have := h.mono h2 hb.le; change α ≤ A (ix A N α) at h3; linarith
  · intro h1
    have := Nat.find_min _ h1; push_neg at this; exact this.2
theorem ix_len (h : Gr A N l) {α β : ℝ} (hab : α ≤ β) : ((ix A N β - ix A N α : ℕ) : ℝ) ≤ (β - α) / l + 1 := by
  have h0 := h.pos
  have q : 0 ≤ (β - α) / l := div_nonneg (by linarith) h0.le
  by_cases hc : ix A N α < ix A N β
  · have b2 := ix_le A N β
    have h1 : α ≤ A (ix A N α) := by by_contra h1; exact lt_irrefl _ ((ix_lt h (by omega)).1 (not_le.1 h1))
    have h2 : A (ix A N β - 1) < β := (ix_lt h (by omega)).2 (by omega)
    have h3 := h.dist (show ix A N α ≤ ix A N β - 1 by omega) (by omega)
    have e : ((ix A N β - ix A N α : ℕ) : ℝ) = (ix A N β - 1 - ix A N α : ℕ) + 1 := by
      have : ix A N β - ix A N α = (ix A N β - 1 - ix A N α) + 1 := by omega
      rw [this]; push_cast; ring
    rw [e, ← sub_le_iff_le_add, add_sub_cancel_right, le_div_iff₀ h0]; linarith
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 hc)]; push_cast; linarith
/-- the elementary interval of a point -/
theorem Gr.find (h : Gr A N l) {y : ℝ} (h0 : A 0 ≤ y) (h1 : y < A N) : ∃ b < N, A b ≤ y ∧ y < A (b + 1) := by
  induction N with
  | zero => linarith
  | succ n ih =>
    by_cases hc : y < A n
    · obtain ⟨b, hb, h2⟩ := ih ⟨h.pos, fun k hk => h.gap k (by omega)⟩ hc; exact ⟨b, by omega, h2⟩
    · exact ⟨n, by omega, not_lt.1 hc, h1⟩
theorem Gr.uniq (h : Gr A N l) {y : ℝ} {b b' : ℕ} (hb : b < N) (hb' : b' < N) (h1 : A b ≤ y ∧ y < A (b + 1)) (h2 : A b' ≤ y ∧ y < A (b' + 1)) : b = b' := by
  rcases lt_trichotomy b b' with hc | hc | hc
  · have := h.mono (show b + 1 ≤ b' by omega) hb'.le; linarith [h1.2, h2.1]
  · exact hc
  · have := h.mono (show b' + 1 ≤ b by omega) hb.le; linarith [h2.2, h1.1]
section rect
variable {ι : Type*} {s : Finset ι} {p q : ι → ℝ} {w : ι → ℝ} {K : ℝ}
open Classical in
/-- items in an elementary tile -/
def tl (s : Finset ι) (p q : ι → ℝ) (A C : ℕ → ℝ) (b c : ℕ) : Finset ι := s.filter fun i => (A b ≤ p i ∧ p i < A (b + 1)) ∧ C c ≤ q i ∧ q i < C (c + 1)
open Classical in
/-- items in a rectangle -/
def rc (s : Finset ι) (p q : ι → ℝ) (α β γ δ : ℝ) : Finset ι := s.filter fun i => (α ≤ p i ∧ p i < β) ∧ γ ≤ q i ∧ q i < δ
open Classical in
theorem fib (hA : Gr A N l) (hC : Gr C M l) (hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A N) ∧ C 0 ≤ q i ∧ q i < C M) (R : ι → Prop) [DecidablePred R] {G : Type*} [AddCommMonoid G] (f : ι → G) :
    ∑ i ∈ s.filter R, f i = ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range M, ∑ i ∈ (tl s p q A C b c).filter R, f i := by
  rw [← Finset.sum_product']
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, tl]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp i h1
      obtain ⟨b, hb, h3⟩ := hA.find a1 a2; obtain ⟨c, hc, h4⟩ := hC.find a3 a4
      exact ⟨(b, c), ⟨hb, hc⟩, ⟨h1, h3, h4⟩, h2⟩
    · rintro ⟨-, -, ⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · intro x hx y hy hne
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hy
    refine Finset.disjoint_left.2 fun i h1 h2 => hne ?_
    simp only [Finset.mem_filter, tl] at h1 h2
    exact Prod.ext (hA.uniq hx.1 hy.1 h1.1.2.1 h2.1.2.1) (hC.uniq hx.2 hy.2 h1.1.2.2 h2.1.2.2)
open Classical in
theorem rect (hA : Gr A N l) (hC : Gr C M l) (hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A N) ∧ C 0 ≤ q i ∧ q i < C M) (hK : ∀ b < N, ∀ c < M, ∑ i ∈ tl s p q A C b c, |w i| ≤ K) (K0 : 0 ≤ K) (α β γ δ : ℝ) :
    |∑ i ∈ rc s p q α β γ δ, w i - ∑ b ∈ Finset.Ico (ix A N α) (ix A N β), ∑ c ∈ Finset.Ico (ix C M γ) (ix C M δ), ∑ i ∈ tl s p q A C b c, w i| ≤
      K * (2 * ((ix A N β - ix A N α : ℕ) + 1) + 2 * ((ix C M δ - ix C M γ : ℕ) + 1)) := by
  set b1 := ix A N α with hb1; set b2 := ix A N β with hb2; set c1 := ix C M γ with hc1; set c2 := ix C M δ with hc2
  have B1 : b1 ≤ N := ix_le _ _ _; have C1 : c1 ≤ M := ix_le _ _ _; have B2 : b2 ≤ N := ix_le _ _ _; have C2 : c2 ≤ M := ix_le _ _ _
  unfold rc
  rw [fib hA hC hp]
  have e2 : ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, w i =
      ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range M, if (b1 ≤ b ∧ b < b2) ∧ c1 ≤ c ∧ c < c2 then ∑ i ∈ tl s p q A C b c, w i else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨b, c⟩; simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, h1, h2⟩
    · rintro ⟨-, h⟩; exact h
  rw [e2, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_sub_distrib]
  let Bad : Finset (ℕ × ℕ) := ({b1 - 1, b2 - 1} ×ˢ Finset.Ico (c1 - 1) c2) ∪ (Finset.Ico (b1 - 1) b2 ×ˢ {c1 - 1, c2 - 1})
  have cb : (Bad.card : ℝ) ≤ 2 * ((b2 - b1 : ℕ) + 1) + 2 * ((c2 - c1 : ℕ) + 1) := by
    have t : ∀ a b : ℕ, ({a, b} : Finset ℕ).card ≤ 2 := fun a b => Finset.card_le_two
    have h1 : Bad.card ≤ 2 * (c2 - c1 + 1) + (b2 - b1 + 1) * 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
      exact add_le_add (Nat.mul_le_mul (t _ _) (by omega)) (Nat.mul_le_mul (by omega) (t _ _))
    have h2 : (Bad.card : ℝ) ≤ ((2 * (c2 - c1 + 1) + (b2 - b1 + 1) * 2 : ℕ) : ℝ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ x ∈ Finset.range N ×ˢ Finset.range M, |∑ i ∈ (tl s p q A C x.1 x.2).filter (fun i => (α ≤ p i ∧ p i < β) ∧ γ ≤ q i ∧ q i < δ), w i -
      (if (b1 ≤ x.1 ∧ x.1 < b2) ∧ c1 ≤ x.2 ∧ x.2 < c2 then ∑ i ∈ tl s p q A C x.1 x.2, w i else 0)| ≤ if x ∈ Bad then K else 0 := by
    rintro ⟨b, c⟩ hx
    obtain ⟨hb, hc⟩ := Finset.mem_product.1 hx
    rw [Finset.mem_range] at hb hc; simp only at hb hc ⊢
    have sub : ∑ i ∈ (tl s p q A C b c).filter (fun i => (α ≤ p i ∧ p i < β) ∧ γ ≤ q i ∧ q i < δ), |w i| ≤ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans (hK b hb c hc)
    by_cases hin : (b1 ≤ b ∧ b < b2) ∧ c1 ≤ c ∧ c < c2
    · rw [if_pos hin, ← Finset.sum_filter_add_sum_filter_not (tl s p q A C b c) fun i => (α ≤ p i ∧ p i < β) ∧ γ ≤ q i ∧ q i < δ, sub_add_cancel_left, abs_neg]
      by_cases hB : (b, c) ∈ Bad
      · rw [if_pos hB]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans (hK b hb c hc))
      · rw [if_neg hB, Finset.filter_eq_empty_iff.2, Finset.sum_empty, abs_zero]
        intro i hi; rw [not_not]
        simp only [Bad, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hB
        push_neg at hB
        have n1 : b ≠ b2 - 1 := fun h => by have := hB.1 (Or.inr h) (by omega); omega
        have n2 : c ≠ c2 - 1 := fun h => by have := (hB.2 ⟨by omega, by omega⟩).2; omega
        simp only [tl, Finset.mem_filter] at hi
        have u1 : A (b + 1) < β := (ix_lt hA (by omega)).2 (by omega)
        have u2 : C (c + 1) < δ := (ix_lt hC (by omega)).2 (by omega)
        have v1 : α ≤ A b := by by_contra h; have := (ix_lt hA hb).1 (not_le.1 h); omega
        have v2 : γ ≤ C c := by by_contra h; have := (ix_lt hC hc).1 (not_le.1 h); omega
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [if_neg hin, sub_zero]
      by_cases hB : (b, c) ∈ Bad
      · rw [if_pos hB]; exact (Finset.abs_sum_le_sum_abs _ _).trans sub
      · rw [if_neg hB, Finset.filter_eq_empty_iff.2, Finset.sum_empty, abs_zero]
        rintro i hi ⟨⟨r1, r2⟩, r3, r4⟩
        simp only [tl, Finset.mem_filter] at hi
        obtain ⟨-, ⟨t1, t2⟩, t3, t4⟩ := hi
        have u1 : b < b2 := (ix_lt hA hb).1 (by linarith)
        have u2 : c < c2 := (ix_lt hC hc).1 (by linarith)
        have v1 : b1 ≤ b + 1 := by by_contra h; have := (ix_lt hA (show b + 1 < N by omega)).2 (not_le.1 h); linarith
        have v2 : c1 ≤ c + 1 := by by_contra h; have := (ix_lt hC (show c + 1 < M by omega)).2 (not_le.1 h); linarith
        apply hB
        simp only [Bad, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
        by_cases g : b1 ≤ b
        · right; exact ⟨⟨by omega, u1⟩, Or.inl (by by_contra; exact hin ⟨⟨g, u1⟩, by omega, u2⟩)⟩
        · left; exact ⟨Or.inl (by omega), by omega, u2⟩
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ cb) K0
  exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
/-- **bound of a flux through a rectangle in any position** -/
theorem rect_bd (hA : Gr A N l) (hC : Gr C M l) (hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A N) ∧ C 0 ≤ q i ∧ q i < C M) (hK : ∀ b < N, ∀ c < M, ∑ i ∈ tl s p q A C b c, |w i| ≤ K) (K0 : 0 ≤ K)
    {U E : ℝ} (U0 : 0 ≤ U) (E0 : 0 ≤ E) (H : ∀ b1 b2 c1 c2, b1 ≤ b2 → b2 ≤ N → c1 ≤ c2 → c2 ≤ M → |∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, w i| ≤ U * ((b2 - b1 : ℕ) * (c2 - c1 : ℕ)) + E * (1 + (b2 - b1 : ℕ) + (c2 - c1 : ℕ)))
    {α β γ δ : ℝ} (hab : α ≤ β) (hcd : γ ≤ δ) {n m : ℝ} (hn : (β - α) / l + 2 ≤ n) (hm : (δ - γ) / l + 2 ≤ m) :
    |∑ i ∈ rc s p q α β γ δ, w i| ≤ U * (n * m) + (E + 2 * K) * (1 + n + m) := by
  have h := rect hA hC hp hK K0 α β γ δ
  have x1 := ix_len hA hab; have x2 := ix_len hC hcd
  have q1 : 0 ≤ (β - α) / l := div_nonneg (by linarith) hA.pos.le
  have q2 : 0 ≤ (δ - γ) / l := div_nonneg (by linarith) hA.pos.le
  have H' : |∑ b ∈ Finset.Ico (ix A N α) (ix A N β), ∑ c ∈ Finset.Ico (ix C M γ) (ix C M δ), ∑ i ∈ tl s p q A C b c, w i| ≤ U * (n * m) + E * (1 + n + m) := by
    by_cases c1 : ix A N α ≤ ix A N β
    · by_cases c2 : ix C M γ ≤ ix C M δ
      · refine (H _ _ _ _ c1 (ix_le _ _ _) c2 (ix_le _ _ _)).trans ?_
        have : ((ix A N β - ix A N α : ℕ) : ℝ) * (ix C M δ - ix C M γ : ℕ) ≤ n * m := mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by linarith)
        have : E * (1 + ((ix A N β - ix A N α : ℕ) : ℝ) + (ix C M δ - ix C M γ : ℕ)) ≤ E * (1 + n + m) := mul_le_mul_of_nonneg_left (by linarith) E0
        nlinarith
      · rw [Finset.Ico_eq_empty_of_le (a := ix C M γ) (by omega)]
        have : 0 ≤ n * m := mul_nonneg (by linarith) (by linarith)
        have : 0 ≤ 1 + n + m := by linarith
        simp only [Finset.sum_empty, Finset.sum_const_zero, abs_zero]; positivity
    · rw [Finset.Ico_eq_empty_of_le (a := ix A N α) (by omega)]
      have : 0 ≤ n * m := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ 1 + n + m := by linarith
      simp only [Finset.sum_empty, abs_zero]; positivity
  have h3 : K * (2 * (((ix A N β - ix A N α : ℕ) : ℝ) + 1) + 2 * ((ix C M δ - ix C M γ : ℕ) + 1)) ≤ 2 * K * (1 + n + m) := by nlinarith
  have := abs_sub_abs_le_abs_sub (∑ i ∈ rc s p q α β γ δ, w i) (∑ b ∈ Finset.Ico (ix A N α) (ix A N β), ∑ c ∈ Finset.Ico (ix C M γ) (ix C M δ), ∑ i ∈ tl s p q A C b c, w i)
  linarith
open Classical in
/-- number of items without sign -/
theorem rect_cnt (hA : Gr A N l) (hC : Gr C M l) (hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A N) ∧ C 0 ≤ q i ∧ q i < C M) (hK : ∀ b < N, ∀ c < M, ((tl s p q A C b c).card : ℝ) ≤ K) (K0 : 0 ≤ K)
    {α β γ δ : ℝ} (hab : α ≤ β) (hcd : γ ≤ δ) {n m : ℝ} (hn : (β - α) / l + 2 ≤ n) (hm : (δ - γ) / l + 2 ≤ m) : ((rc s p q α β γ δ).card : ℝ) ≤ K * (n * m) := by
  have x1 := ix_len hA hab; have x2 := ix_len hC hcd
  have sb : rc s p q α β γ δ ⊆ (Finset.Ico (ix A N α - 1) (ix A N β) ×ˢ Finset.Ico (ix C M γ - 1) (ix C M δ)).biUnion fun x => tl s p q A C x.1 x.2 := by
    intro i hi
    obtain ⟨h1, ⟨r1, r2⟩, r3, r4⟩ := Finset.mem_filter.1 hi
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp i h1
    obtain ⟨b, hb, h3⟩ := hA.find a1 a2; obtain ⟨c, hc, h4⟩ := hC.find a3 a4
    refine Finset.mem_biUnion.2 ⟨(b, c), ?_, Finset.mem_filter.2 ⟨h1, h3, h4⟩⟩
    simp only [Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨?_, (ix_lt hA hb).1 (by linarith)⟩, ?_, (ix_lt hC hc).1 (by linarith)⟩
    · by_contra h; have := (ix_lt hA (show b + 1 < N by have := ix_le A N α; omega)).2 (show b + 1 < ix A N α by omega); linarith
    · by_contra h; have := (ix_lt hC (show c + 1 < M by have := ix_le C M γ; omega)).2 (show c + 1 < ix C M γ by omega); linarith
  have q1 : 0 ≤ (β - α) / l := div_nonneg (by linarith) hA.pos.le
  have q2 : 0 ≤ (δ - γ) / l := div_nonneg (by linarith) hA.pos.le
  calc ((rc s p q α β γ δ).card : ℝ) ≤ ((∑ x ∈ Finset.Ico (ix A N α - 1) (ix A N β) ×ˢ Finset.Ico (ix C M γ - 1) (ix C M δ), (tl s p q A C x.1 x.2).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card sb).trans Finset.card_biUnion_le
    _ ≤ ∑ x ∈ Finset.Ico (ix A N α - 1) (ix A N β) ×ˢ Finset.Ico (ix C M γ - 1) (ix C M δ), K := by
        push_cast; refine Finset.sum_le_sum fun x hx => ?_
        simp only [Finset.mem_product, Finset.mem_Ico] at hx
        have := ix_le A N β; have := ix_le C M δ
        exact hK _ (by omega) _ (by omega)
    _ = K * (((ix A N β - (ix A N α - 1) : ℕ) : ℝ) * ((ix C M δ - (ix C M γ - 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_product, Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul]; push_cast; ring
    _ ≤ K * (n * m) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by linarith)) K0
        · have : ((ix A N β - (ix A N α - 1) : ℕ) : ℝ) ≤ ((ix A N β - ix A N α : ℕ) : ℝ) + 1 := by exact_mod_cast (show ix A N β - (ix A N α - 1) ≤ ix A N β - ix A N α + 1 by omega)
          linarith
        · have : ((ix C M δ - (ix C M γ - 1) : ℕ) : ℝ) ≤ ((ix C M δ - ix C M γ : ℕ) : ℝ) + 1 := by exact_mod_cast (show ix C M δ - (ix C M γ - 1) ≤ ix C M δ - ix C M γ + 1 by omega)
          linarith
end rect
/-- mixed difference -/
def mx {G : Type*} [AddCommGroup G] (g : ℕ → ℕ → G) (b b' c c' : ℕ) : G := (g b' c' - g b c') - (g b' c - g b c)
theorem sum_mx {G : Type*} [AddCommGroup G] (g : ℕ → ℕ → G) {b1 b2 c1 c2 : ℕ} (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, mx g b (b + 1) c (c + 1) = mx g b1 b2 c1 c2 := by
  have h1 : ∀ b, ∑ c ∈ Finset.Ico c1 c2, mx g b (b + 1) c (c + 1) = mx g b (b + 1) c1 c2 := fun b => by
    induction c2, hc using Nat.le_induction with
    | base => simp [mx]
    | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; unfold mx; abel
  rw [Finset.sum_congr rfl fun b _ => h1 b]
  induction b2, hb using Nat.le_induction with
  | base => simp [mx]
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; unfold mx; abel
/-- rounding of a two-dimensional prefix sum: error at most 2 on every rectangle -/
theorem mx_round (g : ℕ → ℕ → ℝ) (b b' c c' : ℕ) : |((mx (fun b c => round (g b c)) b b' c c' : ℤ) : ℝ) - mx g b b' c c'| ≤ 2 := by
  unfold mx; push_cast
  have h1 := abs_sub_round (g b' c'); have h2 := abs_sub_round (g b c'); have h3 := abs_sub_round (g b' c); have h4 := abs_sub_round (g b c)
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
/-- **(R1) on all dyadic tiles bounds the discrepancy of every index rectangle by its perimeter** -/
theorem quad {D : ℕ → ℕ × ℕ → ℝ} (hD : Addv D) {J : ℕ} (h : ∀ j ≤ J, ∀ k : ℕ × ℕ, k.1 < 2 ^ j → k.2 < 2 ^ j → |D j k| ≤ 4) :
    ∀ j ≤ J, ∀ b1 b2 c1 c2 : ℕ, b1 ≤ b2 → b2 ≤ 2 ^ j → c1 ≤ c2 → c2 ≤ 2 ^ j → |∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, D j (b, c)| ≤ 4 + 16 * ((b2 - b1 : ℕ) + (c2 - c1 : ℕ)) := by
  intro j
  induction j with
  | zero =>
    intro _ b1 b2 c1 c2 h1 h2 h3 h4
    rw [pow_zero] at h2 h4
    have p1 : (0:ℝ) ≤ ((b2 - b1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have p2 : (0:ℝ) ≤ ((c2 - c1 : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases e1 : b1 = b2
    · subst e1; simp only [Finset.Ico_self, Finset.sum_empty, abs_zero]; positivity
    by_cases e2 : c1 = c2
    · subst e2; simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_const_zero, abs_zero]; positivity
    obtain ⟨rfl, rfl⟩ : b1 = 0 ∧ b2 = 1 := by omega
    obtain ⟨rfl, rfl⟩ : c1 = 0 ∧ c2 = 1 := by omega
    have := h 0 (Nat.zero_le _) (0, 0) (by norm_num) (by norm_num)
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
    norm_num; linarith
  | succ j ih =>
    intro hj b1 b2 c1 c2 h1 h2 h3 h4
    have p1 : (0:ℝ) ≤ ((b2 - b1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have p2 : (0:ℝ) ≤ ((c2 - c1 : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases e1 : b1 = b2
    · subst e1; simp only [Finset.Ico_self, Finset.sum_empty, abs_zero]; positivity
    by_cases e2 : c1 = c2
    · subst e2; simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_const_zero, abs_zero]; positivity
    rw [pow_succ] at h2 h4
    set x1 := (b1 + 1) / 2; set x2 := b2 / 2; set y1 := (c1 + 1) / 2; set y2 := c2 / 2
    have hx : x1 ≤ x2 := by omega
    have hy : y1 ≤ y2 := by omega
    have H := ih (by omega) x1 x2 y1 y2 hx (by omega) hy (by omega)
    have dbl : ∀ (a b : ℕ), a ≤ b → ∀ g : ℕ → ℝ, ∑ k ∈ Finset.Ico (2 * a) (2 * b), g k = ∑ k ∈ Finset.Ico a b, (g (2 * k) + g (2 * k + 1)) := fun a b hab g => by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ n hn ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hn]; ring
    have inner : ∑ b ∈ Finset.Ico (2 * x1) (2 * x2), ∑ c ∈ Finset.Ico (2 * y1) (2 * y2), D (j + 1) (b, c) = ∑ b ∈ Finset.Ico x1 x2, ∑ c ∈ Finset.Ico y1 y2, D j (b, c) := by
      rw [dbl _ _ hx]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dbl _ _ hy, dbl _ _ hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hD j (b, c), Fin.sum_univ_four]; simp [kid]; ring
    set f : ℕ → ℕ → ℝ := fun b c => D (j + 1) (b, c) with hf
    have fb : ∀ b c, b < b2 → c < c2 → |f b c| ≤ 4 := fun b c hb hc => h (j + 1) hj (b, c) (by simp only [pow_succ]; omega) (by simp only [pow_succ]; omega)
    have str : ∀ a a' d d', a' ≤ b2 → d' ≤ c2 → |∑ b ∈ Finset.Ico a a', ∑ c ∈ Finset.Ico d d', f b c| ≤ 4 * ((a' - a : ℕ) * (d' - d : ℕ)) := fun a a' d d' ha hd => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ b ∈ Finset.Ico a a', ∑ c ∈ Finset.Ico d d', (4 : ℝ) := by
            refine Finset.sum_le_sum fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
            rw [Finset.mem_Ico] at hb hc; exact fb b c (by omega) (by omega)
        _ = _ := by simp [Finset.sum_const, Nat.card_Ico]; ring
    have sp : ∀ (g : ℕ → ℝ) (a m n b : ℕ), a ≤ m → m ≤ n → n ≤ b → ∑ k ∈ Finset.Ico a b, g k = ∑ k ∈ Finset.Ico a m, g k + ∑ k ∈ Finset.Ico m n, g k + ∑ k ∈ Finset.Ico n b, g k := fun g a m n b x y z => by
      rw [Finset.sum_Ico_consecutive _ x y, Finset.sum_Ico_consecutive _ (x.trans y) z]
    have e : ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, f b c = ∑ b ∈ Finset.Ico b1 (2 * x1), ∑ c ∈ Finset.Ico c1 c2, f b c + (∑ b ∈ Finset.Ico (2 * x1) (2 * x2), ∑ c ∈ Finset.Ico c1 (2 * y1), f b c +
        ∑ b ∈ Finset.Ico (2 * x1) (2 * x2), ∑ c ∈ Finset.Ico (2 * y1) (2 * y2), f b c + ∑ b ∈ Finset.Ico (2 * x1) (2 * x2), ∑ c ∈ Finset.Ico (2 * y2) c2, f b c) + ∑ b ∈ Finset.Ico (2 * x2) b2, ∑ c ∈ Finset.Ico c1 c2, f b c := by
      rw [sp _ b1 (2 * x1) (2 * x2) b2 (by omega) (by omega) (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 2; exact Finset.sum_congr rfl fun b _ => sp _ c1 (2 * y1) (2 * y2) c2 (by omega) (by omega) (by omega)
    change |∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, f b c| ≤ _
    rw [e]
    change ∑ b ∈ Finset.Ico (2 * x1) (2 * x2), ∑ c ∈ Finset.Ico (2 * y1) (2 * y2), f b c = _ at inner
    rw [inner]
    have s1 := str b1 (2 * x1) c1 c2 (by omega) le_rfl
    have s2 := str (2 * x2) b2 c1 c2 le_rfl le_rfl
    have s3 := str (2 * x1) (2 * x2) c1 (2 * y1) (by omega) (by omega)
    have s4 := str (2 * x1) (2 * x2) (2 * y2) c2 (by omega) le_rfl
    have n1 : ((2 * x1 - b1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show 2 * x1 - b1 ≤ 1 by omega)
    have n2 : ((b2 - 2 * x2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show b2 - 2 * x2 ≤ 1 by omega)
    have n3 : ((2 * y1 - c1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show 2 * y1 - c1 ≤ 1 by omega)
    have n4 : ((c2 - 2 * y2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show c2 - 2 * y2 ≤ 1 by omega)
    have n5 : ((2 * x2 - 2 * x1 : ℕ) : ℝ) ≤ (b2 - b1 : ℕ) := by exact_mod_cast (show 2 * x2 - 2 * x1 ≤ b2 - b1 by omega)
    have n6 : 2 * ((x2 - x1 : ℕ) : ℝ) ≤ (b2 - b1 : ℕ) := by exact_mod_cast (show 2 * (x2 - x1) ≤ b2 - b1 by omega)
    have n7 : 2 * ((y2 - y1 : ℕ) : ℝ) ≤ (c2 - c1 : ℕ) := by exact_mod_cast (show 2 * (y2 - y1) ≤ c2 - c1 by omega)
    have t1 : ((2 * x1 - b1 : ℕ) : ℝ) * (c2 - c1 : ℕ) ≤ 1 * (c2 - c1 : ℕ) := mul_le_mul_of_nonneg_right n1 p2
    have t2 : ((b2 - 2 * x2 : ℕ) : ℝ) * (c2 - c1 : ℕ) ≤ 1 * (c2 - c1 : ℕ) := mul_le_mul_of_nonneg_right n2 p2
    have t3 : ((2 * x2 - 2 * x1 : ℕ) : ℝ) * (2 * y1 - c1 : ℕ) ≤ (b2 - b1 : ℕ) * 1 := mul_le_mul n5 n3 (Nat.cast_nonneg _) p1
    have t4 : ((2 * x2 - 2 * x1 : ℕ) : ℝ) * (c2 - 2 * y2 : ℕ) ≤ (b2 - b1 : ℕ) * 1 := mul_le_mul n5 n4 (Nat.cast_nonneg _) p1
    rw [abs_le] at *
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, H.1, H.2]
end FH.QF
#print axioms FH.QF.rect_bd
#print axioms FH.QF.rect_cnt
#print axioms FH.QF.quad
