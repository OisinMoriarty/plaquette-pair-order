/-
Sharp counting on inherited regular faces (D.13.4, v27 l. 3322).
If B is divisible by the rounding grain then every interval of j original
cells has physical length at least j B - κ. The point is that either
all spatial cells are at least B, or none exceeds B and their TOTAL
shortfall is at most κ. This avoids replacing 6/B² by 6/(B-257)².
-/
import FH.QF_Exc
import FH.QF_Planes
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

def Span (A : ℕ → ℝ) (N : ℕ) (B κ : ℝ) : Prop :=
  ∀ i j, i ≤ j → j ≤ N → ((j - i : ℕ) : ℝ) * B ≤ A j - A i + κ

theorem span_of {A : ℕ → ℝ} {N : ℕ} {B κ : ℝ} (Bp : 0 < B) (k0 : 0 ≤ κ)
    (tot : (N:ℝ) * B ≤ A N - A 0 + κ)
    (one : (∀ i < N, A i + B ≤ A (i+1)) ∨ (∀ i < N, A (i+1) ≤ A i + B)) : Span A N B κ := by
  intro i j ij jN
  rcases one with h|h
  · have g : Gr A N B := ⟨Bp,h⟩
    linarith [g.dist ij jN]
  · have aux : ∀ a b, a ≤ b → b ≤ N → A b ≤ A a + ((b - a : ℕ) : ℝ) * B := by
      intro a b ab bN
      induction b, ab using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Nat.succ_sub hn]; push_cast
        linarith [ih (by omega), h n (by omega)]
    have t1 := aux 0 i (Nat.zero_le _) (ij.trans jN)
    have t2 := aux j N jN le_rfl
    rw [Nat.sub_zero] at t1
    rw [Nat.cast_sub jN] at t2
    rw [Nat.cast_sub ij]; linarith

theorem spanX (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L)
    {B : ℕ} (bpos : 0 < B) (hb : b₀ ∣ B) {s κ : ℝ} {J : ℕ}
    (hs : |(L:ℝ) - s| ≤ κ) (hB : (B:ℝ) ≤ s / 2 ^ J) :
    Span (fun k => (xplane o up lo (lo + L) J k : ℝ)) (2 ^ J) B κ := by
  have k0 := (abs_nonneg _).trans hs
  have h3 : (b₀ : ℤ) ∣ lo + L - o := by
    rw [add_sub_right_comm]; exact dvd_add h1 (by exact_mod_cast h2)
  have e : ∀ i < 2 ^ J, ∃ z : ℤ,
      ((xplane o up lo (lo + L) J (i+1):ℝ) - xplane o up lo (lo + L) J i) - B = 256 * z := by
    intro i hi
    obtain ⟨d1,d2,_⟩ := xplane_mono_D (up := up) h1 h3 (by omega) J i hi
    have d3 := dvd_sub (dvd_sub d2 d1) (show (b₀:ℤ) ∣ (B:ℤ) by exact_mod_cast hb)
    rw [sub_sub_sub_cancel_right] at d3
    obtain ⟨z,hz⟩ := d3
    refine ⟨z, ?_⟩
    change _ = 256 * z at hz
    exact_mod_cast hz
  have h4 : ∀ i < 2 ^ J, |((xplane o up lo (lo + L) J (i+1):ℝ) - xplane o up lo (lo + L) J i) - (L:ℝ) / 2 ^ J| < 256 := by
    intro i hi
    have j := tile_width o up lo L h1 h2 L 0 (by simp) J i hi
    simpa using j
  refine span_of (by exact_mod_cast bpos) k0 ?_ ?_
  · rw [xp0, xp1]; push_cast
    rw [le_div_iff₀ (by positivity)] at hB; linarith [(abs_le.1 hs).1]
  · rcases le_total (B:ℝ) (L / 2 ^ J : ℝ) with h|h
    · left; intro i hi
      obtain ⟨z,hz⟩ := e i hi
      have zh : (-1:ℝ) < z := by linarith [(abs_lt.1 (h4 i hi)).1]
      have zg : 0 ≤ z := by
        have : (-1:ℤ) < z := by exact_mod_cast zh
        omega
      linarith [show (0:ℝ) ≤ z by exact_mod_cast zg]
    · right; intro i hi
      obtain ⟨z,hz⟩ := e i hi
      have zh : (z:ℝ) < 1 := by linarith [(abs_lt.1 (h4 i hi)).2]
      have zg : z ≤ 0 := by
        have : z < (1:ℤ) := by exact_mod_cast zh
        omega
      linarith [show (z:ℝ) ≤ 0 by exact_mod_cast zg]

theorem spanT {Q : Box} {κ B : ℝ} {J : ℕ} (h : |Q.len - Q.s| ≤ κ) (bp : 0 < B) (b : B ≤ Q.s / 2 ^ J) :
    Span (tplane Q J) (2 ^ J) B κ := by
  have eq : ∀ i, tplane Q J (i+1) = tplane Q J i + Q.len / 2 ^ J := fun i => by
    unfold tplane; push_cast; ring
  refine span_of bp ((abs_nonneg _).trans h) ?_ ?_
  · have e : tplane Q J (2 ^ J) - tplane Q J 0 = Q.len := by
      unfold tplane; push_cast; field_simp; ring
    rw [e]; push_cast; rw [le_div_iff₀ (by positivity)] at b; linarith [(abs_le.1 h).1]
  · rcases le_total B (Q.len / 2 ^ J) with t|t
    · left; intro i _; rw [eq]; linarith
    · right; intro i _; rw [eq]; linarith

theorem NQ.span {Q : Box} {κ r : ℝ} {J B : ℕ} (h : NQ Q κ J r) (bp : 0 < B) (hb : b₀ ∣ B)
    (b : (B:ℝ) ≤ r) (f : Face) : Span (pl1 Q f J) (2 ^ J) B κ ∧ Span (pl2 Q f J) (2 ^ J) B κ := by
  rw [h.er] at b
  obtain ⟨l1,l2,l3,l4⟩ := h.lat
  have x := spanX _ Q.ph.up1 _ _ l1 l3 bp hb h.L1 b
  have y := spanX _ Q.ph.up2 _ _ l2 l4 bp hb h.L2 b
  have z := spanT h.len (by exact_mod_cast bp) b
  cases f
  exacts [⟨y,z⟩,⟨y,z⟩,⟨x,z⟩,⟨x,z⟩,⟨x,y⟩,⟨x,y⟩]

section rect
variable {A C : ℕ → ℝ} {N M : ℕ} {l B κ : ℝ}
theorem ix_span (h : Gr A N l) (hA : Span A N B κ) (bp : 0 < B) (k0 : 0 ≤ κ)
    {α β : ℝ} (hab : α ≤ β) : ((ix A N β - ix A N α : ℕ) : ℝ) ≤ (β - α + κ) / B + 1 := by
  have q : 0 ≤ (β - α + κ) / B := div_nonneg (by linarith) bp.le
  by_cases hc : ix A N α < ix A N β
  · have b2 := ix_le A N β
    have h1 : α ≤ A (ix A N α) := by by_contra h1; exact lt_irrefl _ ((ix_lt h (by omega)).1 (not_le.1 h1))
    have h2 : A (ix A N β - 1) < β := (ix_lt h (by omega)).2 (by omega)
    have h3 := hA _ _ (show ix A N α ≤ ix A N β - 1 by omega) (by omega)
    have e : ((ix A N β - ix A N α : ℕ) : ℝ) = (ix A N β - 1 - ix A N α : ℕ) + 1 := by
      have : ix A N β - ix A N α = (ix A N β - 1 - ix A N α) + 1 := by omega
      rw [this]; push_cast; ring
    rw [e, ← sub_le_iff_le_add, add_sub_cancel_right, le_div_iff₀ bp]; linarith
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 hc)]; push_cast; linarith

variable {ι : Type*} {s : Finset ι} {p q : ι → ℝ} {K : ℝ}
-- Cover as in rect_cnt, but using the global shortfall exactly once per side.
open Classical in
theorem rect_cnt_span (sA : Span A N B κ) (sC : Span C M B κ) (bp : 0 < B) (k0 : 0 ≤ κ) (hA : Gr A N l) (hC : Gr C M l) (hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A N) ∧ C 0 ≤ q i ∧ q i < C M) (hK : ∀ b < N, ∀ c < M, ((tl s p q A C b c).card : ℝ) ≤ K) (K0 : 0 ≤ K)
    {α β γ δ : ℝ} (hab : α ≤ β) (hcd : γ ≤ δ) {n m : ℝ} (hn : (β - α + κ) / B + 2 ≤ n) (hm : (δ - γ + κ) / B + 2 ≤ m) : ((rc s p q α β γ δ).card : ℝ) ≤ K * (n * m) := by
  have x1 := ix_span hA sA bp k0 hab; have x2 := ix_span hC sC bp k0 hcd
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
  have q1 : 0 ≤ (β - α + κ) / B := div_nonneg (by linarith) bp.le
  have q2 : 0 ≤ (δ - γ + κ) / B := div_nonneg (by linarith) bp.le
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
end FH.QF
#print axioms FH.QF.NQ.span
#print axioms FH.QF.rect_cnt_span
