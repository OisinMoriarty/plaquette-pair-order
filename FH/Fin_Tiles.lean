/-
FH.Fin_Tiles: dyadic planes and tiles of the shared definitions (B.D1), additivity of `N_P`, `F_P`, `K_P`, `n_P`, the
sum rule (B11), condition (Q) under four-way splits (D.19, D.20). 
-/
import FH.Fin_Flow
import FH.Potential
import Mathlib.Tactic.IntervalCases

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
noncomputable section
namespace FH.Fin
open FH

/-! ## Spatial planes in units of the grain -/

def hlf (up : Bool) (s : ℤ) : ℤ := if up then (s + 1) / 2 else s / 2
/-- the planes of `xplane` in units of `b₀`, counted from the offset -/
def gplane (up : Bool) (α β : ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then α else β
  | j + 1, k => if k % 2 = 0 then gplane up α β j (k / 2)
    else hlf up (gplane up α β j (k / 2) + gplane up α β j (k / 2 + 1))

theorem hlf_spec (up : Bool) (s : ℤ) : s - 1 ≤ 2 * hlf up s ∧ 2 * hlf up s ≤ s + 1 := by
  unfold hlf; split <;> omega

/-- Every plane lies on the rounding lattice, and `xplane` is `o + b₀ · gplane`. -/
theorem xplane_eq (o : ℤ) (up : Bool) (α β : ℤ) : ∀ j k,
    xplane o up (o + 256 * α) (o + 256 * β) j k = o + 256 * gplane up α β j k
  | 0, k => by simp only [xplane, gplane]; split <;> rfl
  | j + 1, k => by
    simp only [xplane, gplane]
    split
    · exact xplane_eq o up α β j _
    · rw [xplane_eq o up α β j, xplane_eq o up α β j]
      set a := gplane up α β j (k / 2)
      set b := gplane up α β j (k / 2 + 1)
      have h : (((o + 256 * a + (o + 256 * b) : ℤ) : ℚ) / 2 - o) / (b₀ : ℕ) = ((a + b : ℤ) : ℚ) / (2 : ℕ) := by
        simp only [b₀]; push_cast; ring
      have hb : ((b₀ : ℕ) : ℤ) = 256 := rfl
      unfold roundTo hlf
      rw [h, hb, Rat.floor_intCast_div_natCast]
      cases up
      · simp
      · simp only [if_true]
        congr 2
        rw [Int.ceil_eq_iff]
        have h1 := Int.emod_add_mul_ediv (a + b + 1) 2
        have h2 := Int.emod_two_eq_zero_or_one (a + b + 1)
        have h3 : ((a + b + 1 : ℤ) : ℚ) = (((a + b + 1) % 2 : ℤ) : ℚ) + 2 * (((a + b + 1) / 2 : ℤ) : ℚ) := by
          exact_mod_cast h1.symm
        push_cast at h3 ⊢
        rcases h2 with h2 | h2 <;> rw [h2] at h3 <;> push_cast at h3 <;> constructor <;> linarith

section gp
variable {up : Bool} {α β : ℤ}

theorem gplane_step (h : α ≤ β) : ∀ j k, gplane up α β j k ≤ gplane up α β j (k + 1)
  | 0, k => by simp only [gplane]; split <;> split <;> omega
  | j + 1, k => by
    have h1 := gplane_step h j (k / 2)
    have h2 := hlf_spec up (gplane up α β j (k / 2) + gplane up α β j (k / 2 + 1))
    simp only [gplane]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e2 : (2 * m) / 2 = m := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      simp only [Nat.mul_mod_right, if_true, e1, one_ne_zero, if_false, e2, e3] at *
      omega
    · have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      have e4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [e1, one_ne_zero, if_false, e2, e3, e4, if_true] at *
      omega

/-- Widths in grains: each interval of level `j` is the floor or the ceiling of `W/2^j`. -/
theorem gplane_width : ∀ j k, k < 2 ^ j →
    2 ^ j * (gplane up α β j (k + 1) - gplane up α β j k - 1) < β - α ∧
    β - α < 2 ^ j * (gplane up α β j (k + 1) - gplane up α β j k + 1)
  | 0, k, hk => by
    have : k = 0 := by simpa using hk
    subst this; simp [gplane]
  | j + 1, k, hk => by
    have h1 := gplane_width j (k / 2) (by rw [pow_succ] at hk; omega)
    have h2 := hlf_spec up (gplane up α β j (k / 2) + gplane up α β j (k / 2 + 1))
    have hp : (0 : ℤ) < 2 ^ j := by positivity
    have key : ∀ w w' : ℤ, 2 ^ j * (w - 1) < β - α ∧ β - α < 2 ^ j * (w + 1) → w - 1 ≤ 2 * w' → 2 * w' ≤ w + 1 →
        2 ^ (j+1) * (w' - 1) < β - α ∧ β - α < 2 ^ (j+1) * (w' + 1) := by
      intro w w' h h3 h4
      rw [pow_succ]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
      · nlinarith [mul_le_mul_of_nonneg_left h3 hp.le]
    simp only [gplane]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e2 : (2 * m) / 2 = m := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      simp only [Nat.mul_mod_right, if_true, e1, one_ne_zero, if_false, e2, e3] at *
      exact key _ _ h1 (by omega) (by omega)
    · have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      have e4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [e1, one_ne_zero, if_false, e2, e3, e4, if_true] at *
      exact key _ _ h1 (by omega) (by omega)

/-- "Two intervals of one level differ by at most one grain" (B.D1). -/
theorem width_diff (j k l : ℕ) (hk : k < 2 ^ j) (hl : l < 2 ^ j) :
    |(gplane up α β j (k + 1) - gplane up α β j k) - (gplane up α β j (l + 1) - gplane up α β j l)| ≤ 1 := by
  have h1 := gplane_width (up := up) (α := α) (β := β) j k hk
  have h2 := gplane_width (up := up) (α := α) (β := β) j l hl
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have h3 := lt_of_mul_lt_mul_left (h1.1.trans h2.2) hp.le
  have h4 := lt_of_mul_lt_mul_left (h2.1.trans h1.2) hp.le
  rw [abs_le]; omega

/-- "A plane differs from its ideal fraction by at most one grain per level" (B.D1): in fact by half a grain per
level. The ideal fraction is that of the actual side. -/
theorem plane_ideal : ∀ j k, k ≤ 2 ^ j →
    2 * |2 ^ j * gplane up α β j k - (2 ^ j * α + k * (β - α))| ≤ j * 2 ^ j
  | 0, k, hk => by
    have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl <;> simp [gplane]
  | j + 1, k, hk => by
    have h2 := hlf_spec up (gplane up α β j (k / 2) + gplane up α β j (k / 2 + 1))
    have hp : (0 : ℤ) < 2 ^ j := by positivity
    simp only [gplane]
    rw [pow_succ] at hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have h1 := plane_ideal j m (by omega)
      have e2 : (2 * m) / 2 = m := by omega
      simp only [Nat.mul_mod_right, if_true, e2]
      have : (2 : ℤ) ^ (j+1) * gplane up α β j m - (2 ^ (j+1) * α + ((2 * m : ℕ) : ℤ) * (β - α)) =
          2 * (2 ^ j * gplane up α β j m - (2 ^ j * α + m * (β - α))) := by push_cast; ring
      rw [this, abs_mul, abs_two, pow_succ]
      push_cast
      nlinarith
    · have h1 := plane_ideal j m (by omega)
      have h3 := plane_ideal j (m + 1) (by omega)
      have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      simp only [e1, one_ne_zero, if_false, e3] at h2 ⊢
      set a := gplane up α β j m
      set b := gplane up α β j (m + 1)
      have h4 := mul_le_mul_of_nonneg_left h2.1 hp.le
      have h5 := mul_le_mul_of_nonneg_left h2.2 hp.le
      have : (2 : ℤ) ^ (j+1) * hlf up (a + b) - (2 ^ (j+1) * α + ((2 * m + 1 : ℕ) : ℤ) * (β - α)) =
          (2 ^ j * a - (2 ^ j * α + m * (β - α))) + (2 ^ j * b - (2 ^ j * α + ((m + 1 : ℕ) : ℤ) * (β - α))) +
            2 ^ j * (2 * hlf up (a + b) - (a + b)) := by push_cast; ring
      rw [this]
      have h6 : |(2 : ℤ) ^ j * (2 * hlf up (a + b) - (a + b))| ≤ 2 ^ j := by
        rw [abs_le]; constructor <;> nlinarith
      have h7 := abs_add_three (2 ^ j * a - (2 ^ j * α + m * (β - α)))
        (2 ^ j * b - (2 ^ j * α + ((m + 1 : ℕ) : ℤ) * (β - α))) (2 ^ j * (2 * hlf up (a + b) - (a + b)))
      rw [pow_succ]
      push_cast at *
      nlinarith
end gp

/-- "The grid of a dyadic sub-box is the restriction of the grid of the box, if both have the same rounding
directions" (B.D1). -/
theorem xplane_restrict (o : ℤ) (up : Bool) (lo hi : ℤ) (j k : ℕ) : ∀ i m, m ≤ 2 ^ i →
    xplane o up (xplane o up lo hi j k) (xplane o up lo hi j (k + 1)) i m = xplane o up lo hi (j + i) (2 ^ i * k + m)
  | 0, m, hm => by
    have : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases this with rfl | rfl <;> simp [xplane]
  | i + 1, m, hm => by
    rw [pow_succ] at hm
    have e : 2 ^ (i+1) * k + m = 2 * (2 ^ i * k) + m := by rw [pow_succ]; ring
    rw [e, ← Nat.add_assoc]
    simp only [xplane]
    have e1 : (2 * (2 ^ i * k) + m) % 2 = m % 2 := by omega
    have e2 : (2 * (2 ^ i * k) + m) / 2 = 2 ^ i * k + m / 2 := by omega
    rw [e1, e2, xplane_restrict o up lo hi j k i (m / 2) (by omega)]
    split
    · rfl
    · rw [xplane_restrict o up lo hi j k i (m / 2 + 1) (by omega), Nat.add_assoc]

/-- last level: `𝖡 ≤ 2^{-J}s < 2𝖡` (B.D1). -/
theorem lastLevel_spec (B : ℕ) (s : ℝ) (hB : 0 < B) (hs : (B : ℝ) ≤ s) :
    (B : ℝ) ≤ s / 2 ^ lastLevel B s ∧ s / 2 ^ lastLevel B s < 2 * B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : 1 ≤ s / B := by rw [le_div_iff₀ hB']; linarith
  have h2 : ⌊s / B⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊s / B⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  have h3 : (2 : ℝ) ^ lastLevel B s ≤ s / B := by
    have := Nat.pow_log_le_self 2 h2
    exact (by exact_mod_cast this : (2 : ℝ) ^ lastLevel B s ≤ ⌊s / B⌋₊).trans (Nat.floor_le (by linarith))
  have h4 : s / B < 2 ^ (lastLevel B s + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊s / B⌋₊
    have h5 : (⌊s / B⌋₊ + 1 : ℝ) ≤ 2 ^ (lastLevel B s + 1) := by exact_mod_cast this
    exact (Nat.lt_floor_add_one _).trans_le h5
  have hp : (0 : ℝ) < 2 ^ lastLevel B s := by positivity
  rw [le_div_iff₀ hB'] at h3
  rw [div_lt_iff₀ hB', pow_succ] at h4
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-! ## Grids of halvings and the tile regions -/

/-- a family of planes in which the planes of a level are planes of the next -/
structure Halving (p : ℕ → ℕ → ℝ) : Prop where
  mono : ∀ j k, p j k ≤ p j (k + 1)
  even : ∀ j k, p (j + 1) (2 * k) = p j k

namespace Halving
variable {p : ℕ → ℕ → ℝ} (h : Halving p)
include h
theorem zero (j : ℕ) : p j 0 = p 0 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← ih]; exact h.even j 0
theorem last (j : ℕ) : p j (2 ^ j) = p 0 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← ih, pow_succ, mul_comm]; exact h.even j _
theorem monotone (j : ℕ) : Monotone (p j) := monotone_nat_of_le_succ (h.mono j)

/-- exactly one interval of a level contains a given point -/
theorem unique (j : ℕ) (y : ℝ) (hy : y ∈ Set.Ico (p 0 0) (p 0 1)) :
    ∃ k < 2 ^ j, y ∈ Set.Ico (p j k) (p j (k + 1)) ∧ ∀ l, y ∈ Set.Ico (p j l) (p j (l + 1)) → l = k := by
  rw [← h.zero j, ← h.last j] at hy
  have main : ∀ n, y < p j n → ∃ k < n, y ∈ Set.Ico (p j k) (p j (k + 1)) := by
    intro n
    induction n with
    | zero => intro hn; exact absurd hn (not_lt.2 hy.1)
    | succ n ih =>
      intro hn
      by_cases h' : y < p j n
      · obtain ⟨k, hk, hk'⟩ := ih h'; exact ⟨k, by omega, hk'⟩
      · exact ⟨n, by omega, not_lt.1 h', hn⟩
  obtain ⟨k, hk, hk'⟩ := main _ hy.2
  refine ⟨k, hk, hk', fun l hl => ?_⟩
  rcases lt_trichotomy l k with h1 | h1 | h1
  · exact absurd (hl.2.trans_le (h.monotone j h1)) (not_lt.2 hk'.1)
  · exact h1
  · exact absurd (hk'.2.trans_le (h.monotone j h1)) (not_lt.2 hl.1)

theorem sub (j k : ℕ) (hk : k < 2 ^ j) : Set.Ico (p j k) (p j (k + 1)) ⊆ Set.Ico (p 0 0) (p 0 1) := by
  rw [← h.zero j, ← h.last j]
  exact Set.Ico_subset_Ico (h.monotone j (Nat.zero_le _)) (h.monotone j hk)

theorem kids (j k : ℕ) (y : ℝ) :
    (y ∈ Set.Ico (p j k) (p j (k + 1)) ↔
      y ∈ Set.Ico (p (j+1) (2 * k)) (p (j+1) (2 * k + 1)) ∨ y ∈ Set.Ico (p (j+1) (2 * k + 1)) (p (j+1) (2 * k + 1 + 1))) ∧
    ¬ (y ∈ Set.Ico (p (j+1) (2 * k)) (p (j+1) (2 * k + 1)) ∧
      y ∈ Set.Ico (p (j+1) (2 * k + 1)) (p (j+1) (2 * k + 1 + 1))) := by
  have h1 := h.even j k
  have h2 := h.even j (k + 1)
  have h3 := h.mono (j+1) (2 * k)
  have h4 := h.mono (j+1) (2 * k + 1)
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h2
  simp only [Set.mem_Ico]
  rw [← h1, ← h2]
  constructor
  · constructor
    · rintro ⟨a, b⟩
      by_cases hc : y < p (j+1) (2 * k + 1)
      · exact Or.inl ⟨a, hc⟩
      · exact Or.inr ⟨not_lt.1 hc, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨a, b.trans_le h4⟩
      · exact ⟨h3.trans a, b⟩
  · rintro ⟨⟨_, a⟩, ⟨b, _⟩⟩; exact absurd a (not_lt.2 b)
end Halving

/-- the first and second coordinate grids of a face -/
def pl1 (Q : Box) (f : Face) (j k : ℕ) : ℝ := match f with
  | .x1lo | .x1hi => xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k
  | _ => xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k
def pl2 (Q : Box) (f : Face) (j k : ℕ) : ℝ := match f with
  | .tlo | .thi => xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k
  | _ => tplane Q j k

theorem region_eq (Q : Box) (f : Face) (j k1 k2 : ℕ) : (⟨f, j, k1, k2⟩ : Tile).region Q =
    Set.Ico (pl1 Q f j k1) (pl1 Q f j (k1 + 1)) ×ˢ Set.Ico (pl2 Q f j k2) (pl2 Q f j (k2 + 1)) := by
  cases f <;> rfl

theorem halving_x (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L) :
    Halving fun j k => (xplane o up lo (lo + L) j k : ℝ) := by
  obtain ⟨α, hα⟩ := h1
  obtain ⟨W, hW⟩ := h2
  have hb : ((b₀ : ℕ) : ℤ) = 256 := rfl
  have e1 : lo = o + 256 * α := by rw [hb] at hα; omega
  have e2 : lo + L = o + 256 * (α + W) := by rw [hW]; push_cast; rw [hb]; omega
  constructor
  · intro j k
    rw [e2, e1, xplane_eq, xplane_eq]
    have := gplane_step (up := up) (show α ≤ α + W by omega) j k
    exact_mod_cast (by omega : o + 256 * gplane up α (α + W) j k ≤ o + 256 * gplane up α (α + W) j (k + 1))
  · intro j k
    simp [xplane]

theorem halving_t (Q : Box) : Halving (tplane Q) := by
  have := Q.hlen
  constructor
  · intro j k
    unfold tplane
    have : Q.len * (k : ℝ) / 2 ^ j ≤ Q.len * ((k + 1 : ℕ) : ℝ) / 2 ^ j := by
      gcongr; linarith
    linarith
  · intro j k
    unfold tplane; rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; field_simp

section box
variable {Q : Box} (hQ : Q.OnLattice)
include hQ
theorem halving1 (f : Face) : Halving (pl1 Q f) := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ
  cases f <;> first | exact halving_x _ _ _ _ h2 h4 | exact halving_x _ _ _ _ h1 h3
theorem halving2 (f : Face) : Halving (pl2 Q f) := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ
  cases f <;> first | exact halving_t Q | exact halving_x _ _ _ _ h2 h4

/-- **The tiles of a level partition the face** (the face is the tile of level 0). -/
theorem tile_partition (f : Face) (j : ℕ) (y : ℝ × ℝ) (hy : y ∈ (⟨f, 0, 0, 0⟩ : Tile).region Q) :
    ∃ k1 < 2 ^ j, ∃ k2 < 2 ^ j, y ∈ (⟨f, j, k1, k2⟩ : Tile).region Q ∧
      ∀ l1 l2, y ∈ (⟨f, j, l1, l2⟩ : Tile).region Q → l1 = k1 ∧ l2 = k2 := by
  rw [region_eq] at hy
  obtain ⟨k1, h1, h2, h3⟩ := (halving1 hQ f).unique j y.1 hy.1
  obtain ⟨k2, h4, h5, h6⟩ := (halving2 hQ f).unique j y.2 hy.2
  refine ⟨k1, h1, k2, h4, by rw [region_eq]; exact ⟨h2, h5⟩, fun l1 l2 hl => ?_⟩
  rw [region_eq] at hl
  exact ⟨h3 _ hl.1, h6 _ hl.2⟩

theorem tile_sub (f : Face) (j k1 k2 : ℕ) (h1 : k1 < 2 ^ j) (h2 : k2 < 2 ^ j) :
    (⟨f, j, k1, k2⟩ : Tile).region Q ⊆ (⟨f, 0, 0, 0⟩ : Tile).region Q := by
  rw [region_eq, region_eq]
  exact Set.prod_mono ((halving1 hQ f).sub j k1 h1) ((halving2 hQ f).sub j k2 h2)

open Classical in
/-- indicator form of "the four children partition the parent" -/
theorem kids_ind {A : Type*} [AddCommMonoid A] (f : Face) (j : ℕ) (k : ℕ × ℕ) (y : ℝ × ℝ) (x : A) :
    (if y ∈ (⟨f, j, k.1, k.2⟩ : Tile).region Q then x else 0) =
      ∑ c : Fin 4, if y ∈ (⟨f, j + 1, (kid k c).1, (kid k c).2⟩ : Tile).region Q then x else 0 := by
  simp only [region_eq, Fin.sum_univ_four, kid, Set.mem_prod]
  obtain ⟨a1, a2⟩ := (halving1 hQ f).kids j k.1 y.1
  obtain ⟨b1, b2⟩ := (halving2 hQ f).kids j k.2 y.2
  simp only [a1, b1]
  have n1 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have n2 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have n3 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have n4 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [n1, n2, n3, n4, Nat.zero_div, Nat.zero_mod, add_zero, Nat.reduceDiv, Nat.reduceMod]
  by_cases q1 : y.1 ∈ Set.Ico (pl1 Q f (j+1) (2 * k.1)) (pl1 Q f (j+1) (2 * k.1 + 1)) <;>
  by_cases q2 : y.1 ∈ Set.Ico (pl1 Q f (j+1) (2 * k.1 + 1)) (pl1 Q f (j+1) (2 * k.1 + 1 + 1)) <;>
  by_cases q3 : y.2 ∈ Set.Ico (pl2 Q f (j+1) (2 * k.2)) (pl2 Q f (j+1) (2 * k.2 + 1)) <;>
  by_cases q4 : y.2 ∈ Set.Ico (pl2 Q f (j+1) (2 * k.2 + 1)) (pl2 Q f (j+1) (2 * k.2 + 1 + 1)) <;>
  first
  | (exfalso; revert a2; simp only [q1, q2, and_self, not_true_eq_false, false_imp_iff]; done)
  | (exfalso; revert b2; simp only [q3, q4, and_self, not_true_eq_false, false_imp_iff]; done)
  | simp only [q1, q2, q3, q4, or_true, true_or, or_false, false_or, and_true, true_and, and_false, false_and,
      if_true, if_false, add_zero, zero_add]

/-- **Children partition their parent.** -/
theorem kids_partition (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    (⟨f, j, k.1, k.2⟩ : Tile).region Q = ⋃ c : Fin 4, (⟨f, j + 1, (kid k c).1, (kid k c).2⟩ : Tile).region Q ∧
    ∀ c c' : Fin 4, c ≠ c' → Disjoint ((⟨f, j + 1, (kid k c).1, (kid k c).2⟩ : Tile).region Q)
      ((⟨f, j + 1, (kid k c').1, (kid k c').2⟩ : Tile).region Q) := by
  classical
  have key := fun y => kids_ind (A := ℕ) hQ f j k y 1
  constructor
  · ext y
    rw [Set.mem_iUnion]
    have := key y
    constructor
    · intro hy
      rw [if_pos hy] at this
      by_contra hc
      push_neg at hc
      rw [sum_eq_zero fun c _ => if_neg (hc c)] at this
      omega
    · rintro ⟨c, hc⟩
      by_contra hy
      rw [if_neg hy] at this
      have h2 := (sum_eq_zero_iff.1 this.symm) c (mem_univ c)
      rw [if_pos hc] at h2; omega
  · intro c c' hne
    rw [Set.disjoint_left]
    intro y h1 h2
    have := key y
    rw [← sum_erase_add _ _ (mem_univ c), if_pos h1,
      ← sum_erase_add _ _ (mem_erase.2 ⟨hne.symm, mem_univ c'⟩), if_pos h2] at this
    split at this <;> omega
end box

/-! ## Additivity of `N_P`, `F_P`, `K_P`, `n_P` -/

section add
open Classical

theorem sum_filter_list {α A : Type*} [AddCommMonoid A] (l : List α) (p : α → Prop)
    [d : DecidablePred p] [d' : DecidablePred p] (g : α → A) :
    ((l.filter fun a => @decide (p a) (d a)).map g).sum = (l.map fun a => @ite _ (p a) (d' a) (g a) 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem sum_list_comm {α ι A : Type*} [AddCommMonoid A] (l : List α) (s : Finset ι) (g : ι → α → A) :
    (l.map fun a => ∑ i ∈ s, g i a).sum = ∑ i ∈ s, (l.map (g i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sum_add_distrib]

/-- sum of `g` over the actions on a tile -/
def onSum {A : Type*} [AddCommMonoid A] (Q : Box) (lam : Record) (g : Action → A) (T : Tile) : A :=
  ((onTile Q lam T).map g).sum
/-- sum of `φ` over the sites of a tile -/
def siteSum (Q : Box) (φ : Site → ℝ) (T : Tile) : ℝ := ∑ x ∈ T.sites Q, φ x

theorem onSum_eq {A : Type*} [AddCommMonoid A] (Q : Box) (lam : Record) (g : Action → A) (T : Tile) :
    onSum Q lam g T = (lam.acts.map fun a => if a.f = T.f then
      (if a.foot ∈ T.region Q then g a else 0) else 0).sum := by
  unfold onSum onTile
  rw [sum_filter_list]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  by_cases h1 : a.f = T.f <;> simp [h1]

theorem KP_eq (Q : Box) (lam : Record) (T : Tile) : KP Q lam T = onSum Q lam (fun _ => 1) T := by
  simp [KP, onSum]
theorem sumDn_eq (Q : Box) (lam : Record) (T : Tile) :
    sumDn (onTile Q lam T) = onSum Q lam (fun a => a.u.dn) T := rfl
theorem nAdded_eq (Q : Box) (lam : Record) (T : Tile) :
    nAdded Q lam T = onSum Q lam (fun a => if a.kind = .added then 1 else 0) T := by
  unfold nAdded onSum
  rw [← sum_filter_list (onTile Q lam T) (fun a => a.kind = .added) (fun _ => 1)]
  simp

/-- the centred flux as wall data plus action increments -/
theorem flux_eq (P : Params) (Q : Box) (lam : Record) (T : Tile) : flux P Q lam T =
    (if T.f = .thi then siteSum Q (fun x => (lam.whi x).n - P.ν) T else 0) -
    (if T.f = .tlo then siteSum Q (fun x => (lam.wlo x).n - P.ν) T else 0) -
    ((onSum Q lam (fun a => a.u.dn) T : ℤ) : ℝ) := by
  have key : ∀ w : Word, siteSum Q (fun x => ((w x).n : ℝ) - P.ν) T = NP Q w T - P.ν * (T.sites Q).card := by
    intro w; simp [siteSum, NP, count, mul_comm]
  rw [← sumDn_eq, key, key]
  obtain ⟨f, j, k1, k2⟩ := T
  cases f <;> simp [flux]

variable {Q : Box} (hQ : Q.OnLattice)
include hQ

theorem onSum_kids {A : Type*} [AddCommMonoid A] (lam : Record) (g : Action → A) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    onSum Q lam g ⟨f, j, k.1, k.2⟩ = ∑ c, onSum Q lam g ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ := by
  simp only [onSum_eq]
  rw [← sum_list_comm]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  by_cases h : a.f = f
  · simp only [h, if_true]; exact kids_ind hQ f j k a.foot (g a)
  · simp [h]

theorem siteSum_kids (φ : Site → ℝ) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    siteSum Q φ ⟨f, j, k.1, k.2⟩ = ∑ c, siteSum Q φ ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ := by
  simp only [siteSum, Tile.sites, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => kids_ind hQ f j k _ _

/-- **`F_P` adds up over children.** -/
theorem flux_kids (P : Params) (lam : Record) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    flux P Q lam ⟨f, j, k.1, k.2⟩ = ∑ c, flux P Q lam ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ := by
  simp only [flux_eq, sum_sub_distrib]
  rw [onSum_kids hQ]
  push_cast
  congr 1; congr 1 <;>
  · split
    · exact siteSum_kids hQ _ f j k
    · simp
theorem KP_kids (lam : Record) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    KP Q lam ⟨f, j, k.1, k.2⟩ = ∑ c, KP Q lam ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ := by
  simp only [KP_eq]; exact onSum_kids hQ _ _ f j k
/-- **`n_P` adds up over children.** -/
theorem nAdded_kids (lam : Record) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    nAdded Q lam ⟨f, j, k.1, k.2⟩ = ∑ c, nAdded Q lam ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ := by
  simp only [nAdded_eq]; exact onSum_kids hQ _ _ f j k
/-- **`N_P` adds up over children** (temporal faces). -/
theorem NP_kids (w : Word) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    (NP Q w ⟨f, j, k.1, k.2⟩ : ℝ) = ∑ c, (NP Q w ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ : ℝ) := by
  have : ∀ T : Tile, (NP Q w T : ℝ) = siteSum Q (fun x => (w x).n) T := by intro T; simp [NP, count, siteSum]
  simp only [this]; exact siteSum_kids hQ _ f j k

/-! ## (B11): the fluxes of one level add up to the net count -/

omit hQ in
theorem sum_tilesAt {A : Type*} [AddCommMonoid A] (j : ℕ) (G : Tile → A) :
    ∑ T ∈ tilesAt j, G T = ∑ f : Face, ∑ k ∈ range (2 ^ j) ×ˢ range (2 ^ j), G ⟨f, j, k.1, k.2⟩ := by
  unfold tilesAt
  rw [sum_image (by
    rintro ⟨f, a, b⟩ _ ⟨f', a', b'⟩ _ h
    simp only [Tile.mk.injEq] at h
    simp only [Prod.mk.injEq]; tauto), sum_product]

/-- a point of the face is counted once at each level -/
theorem level_ind {A : Type*} [AddCommMonoid A] (f : Face) (j : ℕ) (y : ℝ × ℝ) (x : A)
    (hy : y ∈ (⟨f, 0, 0, 0⟩ : Tile).region Q) :
    ∑ k ∈ range (2 ^ j) ×ˢ range (2 ^ j), (if y ∈ (⟨f, j, k.1, k.2⟩ : Tile).region Q then x else 0) = x := by
  obtain ⟨k1, h1, k2, h2, h3, h4⟩ := tile_partition hQ f j y hy
  rw [sum_eq_single_of_mem (k1, k2) (by simp [h1, h2])]
  · rw [if_pos h3]
  · rintro ⟨l1, l2⟩ _ hne
    refine if_neg fun h => hne ?_
    obtain ⟨rfl, rfl⟩ := h4 l1 l2 h; rfl

omit hQ in
/-- every action has its foot on its face -/
def FeetOn (Q : Box) (lam : Record) : Prop := ∀ a ∈ lam.acts, a.foot ∈ (⟨a.f, 0, 0, 0⟩ : Tile).region Q

theorem onSum_level {A : Type*} [AddCommMonoid A] (lam : Record) (hf : FeetOn Q lam) (g : Action → A) (j : ℕ) :
    ∑ T ∈ tilesAt j, onSum Q lam g T = (lam.acts.map g).sum := by
  simp only [onSum_eq]
  rw [← sum_list_comm]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [sum_tilesAt, sum_eq_single_of_mem a.f (mem_univ _)]
  · simp only [if_true]; exact level_ind hQ a.f j a.foot (g a) (hf a ha)
  · intro f _ hne
    exact sum_eq_zero fun k _ => if_neg fun h => hne h.symm

omit hQ in
theorem site_root (f : Face) (hf : f.temporal = true) (x : Site) (hx : x ∈ Q.sites) :
    ((x.1 : ℝ), (x.2 : ℝ)) ∈ (⟨f, 0, 0, 0⟩ : Tile).region Q := by
  simp only [Box.sites, mem_product, mem_Ico] at hx
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  cases f <;> simp [Face.temporal] at hf <;>
  · simp only [Tile.region, ivl1, ivl2, xplane, Set.mem_prod, Set.mem_Ico]
    simp only [if_true, zero_add, one_ne_zero, if_false]
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem siteSum_level (φ : Site → ℝ) (f : Face) (hf : f.temporal = true) (j : ℕ) :
    ∑ k ∈ range (2 ^ j) ×ˢ range (2 ^ j), siteSum Q φ ⟨f, j, k.1, k.2⟩ = ∑ x ∈ Q.sites, φ x := by
  simp only [siteSum, Tile.sites, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => level_ind hQ f j _ _ (site_root f hf x hx)

/-- **(B11)** (line 630): on every level the centred fluxes add up to `m_Q`. Caps and added actions included. The
hypotheses are that the box is on its rounding lattice and that the foot of every action lies on its face. -/
theorem B11 (P : Params) (lam : Record) (hf : FeetOn Q lam) (j : ℕ) :
    ∑ T ∈ tilesAt j, flux P Q lam T = netCount Q lam := by
  simp only [flux_eq, sum_sub_distrib]
  rw [← Int.cast_sum, onSum_level hQ lam hf, sum_tilesAt, sum_tilesAt,
    sum_eq_single_of_mem Face.thi (mem_univ _) (fun f _ hne => sum_eq_zero fun k _ => if_neg hne),
    sum_eq_single_of_mem Face.tlo (mem_univ _) (fun f _ hne => sum_eq_zero fun k _ => if_neg hne)]
  simp only [if_true]
  rw [siteSum_level hQ _ _ rfl, siteSum_level hQ _ _ rfl]
  simp only [netCount, count, sumDn, sum_sub_distrib]
  push_cast
  ring

omit hQ in
/-- A well formed record whose added actions satisfy the geometric conditions of D.17 has its feet on the faces. -/
theorem feetOn_of_wf (lam : Record) (hw : WellFormed Q lam)
    (ha : ∀ a ∈ lam.added, a.foot = faceFoot a.f a.u.x a.t) : FeetOn Q lam := by
  intro a hm
  obtain ⟨hx, h1, h2, _, h4⟩ := hw a hm
  have hfoot : a.foot = faceFoot a.f a.u.x a.t := by
    by_cases hk : a.kind = .added
    · exact ha a (List.mem_filter.2 ⟨hm, by simpa using hk⟩)
    · have := h4 hk
      revert this
      cases a.f <;> simp only [faceFoot] <;> first | exact fun h => h.1 | exact fun h => h
  rw [hfoot]
  have hs := hx
  simp only [Box.sites, mem_product, mem_Ico] at hx
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hx
  have ht : a.t ∈ ivlt Q 0 0 := by
    have : Q.t1 = Q.t0 + Q.len := rfl
    simp only [ivlt, tplane, Set.mem_Ico]; constructor <;> norm_num <;> linarith
  have i1 : (a.u.x.1 : ℝ) ∈ ivl1 Q 0 0 := by
    simp only [ivl1, xplane, Set.mem_Ico, if_true, zero_add, one_ne_zero, if_false]
    exact ⟨by exact_mod_cast g1, by exact_mod_cast g2⟩
  have i2 : (a.u.x.2 : ℝ) ∈ ivl2 Q 0 0 := by
    simp only [ivl2, xplane, Set.mem_Ico, if_true, zero_add, one_ne_zero, if_false]
    exact ⟨by exact_mod_cast g3, by exact_mod_cast g4⟩
  cases a.f <;> simp only [Tile.region, faceFoot] <;> first | exact ⟨i2, ht⟩ | exact ⟨i1, ht⟩ | exact ⟨i1, i2⟩
end add

/-! ## Widths of tiles -/

/-- Spatial widths of the tiles (in sites) against the nominal width `r = s/2^j`: for a side with `|L - s| ≤ k` the
width differs from `r` by less than one grain plus `k/2^j`. -/
theorem tile_width (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L) (s κ : ℝ)
    (hs : |(L : ℝ) - s| ≤ κ) (j k : ℕ) (hk : k < 2 ^ j) :
    |((xplane o up lo (lo + L) j (k + 1) - xplane o up lo (lo + L) j k : ℤ) : ℝ) - s / 2 ^ j| < 256 + κ / 2 ^ j := by
  obtain ⟨α, hα⟩ := h1
  obtain ⟨W, hW⟩ := h2
  have hb : ((b₀ : ℕ) : ℤ) = 256 := rfl
  have e1 : lo = o + 256 * α := by rw [hb] at hα; omega
  have e2 : lo + L = o + 256 * (α + W) := by rw [hW]; push_cast; rw [hb]; omega
  have e3 : (L : ℝ) = 256 * W := by rw [hW]; push_cast; norm_num [b₀]
  rw [e2, e1, xplane_eq, xplane_eq]
  have hw := gplane_width (up := up) (α := α) (β := α + W) j k hk
  set w := gplane up α (α + W) j (k + 1) - gplane up α (α + W) j k with hwd
  have e4 : o + 256 * gplane up α (α + W) j (k + 1) - (o + 256 * gplane up α (α + W) j k) = 256 * w := by
    rw [hwd]; ring
  rw [e4]
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h3 : (2 : ℝ) ^ j * (w - 1) < W := by exact_mod_cast (by linarith [hw.1] : 2 ^ j * (w - 1) < (W : ℤ))
  have h4 : (W : ℝ) < 2 ^ j * (w + 1) := by exact_mod_cast (by linarith [hw.2] : (W : ℤ) < 2 ^ j * (w + 1))
  rw [abs_le] at hs
  have h5 : ((256 * w : ℤ) : ℝ) - s / 2 ^ j = (2 ^ j * (256 * w) - s) / 2 ^ j := by push_cast; field_simp
  have h6 : (256 : ℝ) + κ / 2 ^ j = (2 ^ j * 256 + κ) / 2 ^ j := by field_simp
  rw [h5, h6, abs_lt, ← neg_div]
  constructor <;> refine (div_lt_div_iff_of_pos_right hp).2 ?_ <;> nlinarith

/-! ## Lemma B.4: the ranked order of caps -/

section ranked
variable {α : Type*} (v : α → ℤ)

/-- zeros and consecutive opposite pairs, in some arrangement -/
inductive Blocks : List α → Prop
  | nil : Blocks []
  | zero (a : α) (l : List α) : v a = 0 → Blocks l → Blocks (a :: l)
  | pair (a b : α) (l : List α) : (v a = 1 ∨ v a = -1) → v b = - v a → Blocks l → Blocks (a :: b :: l)

/-- a residue: nonzero units of one sign -/
def OneSigned (r : List α) : Prop := (∀ a ∈ r, v a = 1) ∨ (∀ a ∈ r, v a = -1)

variable {v}
theorem Blocks.append {l l' : List α} (h : Blocks v l) (h' : Blocks v l') : Blocks v (l ++ l') := by
  induction h with
  | nil => exact h'
  | zero a l h1 _ ih => exact .zero a _ h1 ih
  | pair a b l h1 h2 _ ih => exact .pair a b _ h1 h2 ih

theorem Blocks.sum {l : List α} (h : Blocks v l) : (l.map v).sum = 0 := by
  induction h with
  | nil => rfl
  | zero a l h1 _ ih => simp [h1, ih]
  | pair a b l h1 h2 _ ih => simp [h2, ih]

/-- **Prefix bound**: for blocks followed by a one-signed residue every prefix sum, and every sum over the
complementary final part (a prefix in the reverse order), is at most `|net| + 1`. -/
theorem prefix_bound {p r : List α} (hp : Blocks v p) (hr : OneSigned v r) :
    ∀ l₁ l₂ : List α, p ++ r = l₁ ++ l₂ →
      |(l₁.map v).sum| ≤ |((p ++ r).map v).sum| + 1 ∧ |(l₂.map v).sum| ≤ |((p ++ r).map v).sum| + 1 := by
  induction hp with
  | nil =>
    intro l₁ l₂ h
    simp only [List.nil_append] at h ⊢
    subst h
    have pos : ∀ l : List α, (∀ a ∈ l, v a = 1) → (l.map v).sum = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => intro h; simp [h a (by simp), ih fun b hb => h b (by simp [hb])]; ring
    have neg : ∀ l : List α, (∀ a ∈ l, v a = -1) → (l.map v).sum = -l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => intro h; simp [h a (by simp), ih fun b hb => h b (by simp [hb])]
    rw [List.map_append, List.sum_append]
    rcases hr with hr | hr
    · rw [pos l₁ fun a ha => hr a (by simp [ha]), pos l₂ fun a ha => hr a (by simp [ha])]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      constructor <;> omega
    · rw [neg l₁ fun a ha => hr a (by simp [ha]), neg l₂ fun a ha => hr a (by simp [ha])]
      rw [abs_neg, abs_neg, ← neg_add, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      constructor <;> omega
  | zero a l h1 hl ih =>
    intro l₁ l₂ h
    cases l₁ with
    | nil =>
      rw [List.nil_append] at h; subst h
      simp only [List.map_nil, List.sum_nil, abs_zero]
      exact ⟨by positivity, by linarith⟩
    | cons b l₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih l₁ l₂ h
      simp only [List.cons_append, List.map_cons, List.sum_cons, h1, zero_add]
      exact this
  | pair a b l h1 h2 hl ih =>
    intro l₁ l₂ h
    have hN : ((a :: b :: l ++ r).map v).sum = ((l ++ r).map v).sum := by simp [h2]
    match l₁ with
    | [] =>
      rw [List.nil_append] at h; subst h
      simp only [List.map_nil, List.sum_nil, abs_zero]
      exact ⟨by positivity, by linarith⟩
    | [c] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hN]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2]
      have h3 := abs_nonneg ((l ++ r).map v).sum
      have h4 := abs_le.1 (le_refl |((l ++ r).map v).sum|)
      constructor <;> rw [abs_le] <;> rcases h1 with h1 | h1 <;> rw [h1] <;> constructor <;> linarith
    | c :: d :: l₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      have := ih l₁ l₂ h
      rw [hN]
      simp only [List.map_cons, List.sum_cons, h2, add_neg_cancel_left]
      exact this

/-- the dyadic tree of a time face: elementary tiles with their caps, four children otherwise -/
inductive CapTree (α : Type*)
  | leaf (caps : List α)
  | node (c : Fin 4 → CapTree α)

def CapTree.caps : CapTree α → List α
  | .leaf l => l
  | .node c => (c 0).caps ++ (c 1).caps ++ (c 2).caps ++ (c 3).caps

/-- the tiles below a tile, itself included -/
inductive Sub : CapTree α → CapTree α → Prop
  | refl (t) : Sub t t
  | child (s) (c : Fin 4 → CapTree α) (i) : Sub s (c i) → Sub s (.node c)

variable (v)
/-- **The rank rule of B.D3** (line 533). `Ranked t p r`: the order of the caps of `t` is `p` (paired part) followed by
`r` (residue). Elementary tile: blocks, then a one-signed residue. Parent: the paired parts of the children, then new
opposite pairs `q` taken from the front of the children's residues (`used i`), then what is left (`rest i`),
one-signed; the order of each child is kept. The rule in the text is a special case (zeros first, `+` before `-`). -/
inductive Ranked [DecidableEq α] : CapTree α → List α → List α → Prop
  | leaf (l p r : List α) : (p ++ r).Perm l → Blocks v p → OneSigned v r → Ranked (.leaf l) p r
  | node (c : Fin 4 → CapTree α) (ps rs used rest : Fin 4 → List α) (q r : List α) :
      (∀ i, Ranked (c i) (ps i) (rs i)) → (∀ i j, i ≠ j → ∀ a ∈ (c i).caps, a ∉ (c j).caps) →
      (∀ i, rs i = used i ++ rest i) → Blocks v q → OneSigned v r →
      (∀ i, q.filter (fun a => decide (a ∈ (c i).caps)) = used i) →
      (∀ i, r.filter (fun a => decide (a ∈ (c i).caps)) = rest i) →
      (∀ a ∈ q ++ r, ∃ i, a ∈ (c i).caps) →
      Ranked (.node c) (ps 0 ++ ps 1 ++ ps 2 ++ ps 3 ++ q) r

variable {v} [DecidableEq α]

theorem CapTree.mem_node {c : Fin 4 → CapTree α} {a : α} : a ∈ (CapTree.node c).caps ↔ ∃ i, a ∈ (c i).caps := by
  simp only [CapTree.caps, List.mem_append]
  constructor
  · rintro (((h | h) | h) | h) <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩; fin_cases i <;> simp_all

theorem Ranked.good {t : CapTree α} {p r : List α} (h : Ranked v t p r) :
    Blocks v p ∧ OneSigned v r ∧ ∀ a ∈ p ++ r, a ∈ t.caps := by
  induction h with
  | leaf l p r h1 h2 h3 => exact ⟨h2, h3, fun a ha => h1.mem_iff.1 ha⟩
  | node c ps rs used rest q r _ _ _ hq hr _ _ hmem ih =>
    refine ⟨((((ih 0).1.append (ih 1).1).append (ih 2).1).append (ih 3).1).append hq, hr, fun a ha => ?_⟩
    rw [CapTree.mem_node]
    simp only [List.mem_append] at ha
    have m : ∀ i, a ∈ ps i → ∃ i, a ∈ (c i).caps := fun i h => ⟨i, (ih i).2.2 a (by simp [h])⟩
    rcases ha with ((((h | h) | h) | h) | h) | h
    · exact m 0 h
    · exact m 1 h
    · exact m 2 h
    · exact m 3 h
    · exact hmem a (by simp [h])
    · exact hmem a (by simp [h])

theorem Sub.caps_sub {s t : CapTree α} (h : Sub s t) : ∀ a ∈ s.caps, a ∈ t.caps := by
  induction h with
  | refl => exact fun _ h => h
  | child c i _ ih => exact fun a ha => CapTree.mem_node.2 ⟨i, ih a ha⟩

/-- **The order restricted to any dyadic tile is the ranked order of that tile.** -/
theorem Ranked.restrict {s t : CapTree α} (hs : Sub s t) : ∀ {p r : List α}, Ranked v t p r →
    ∃ p' r', Ranked v s p' r' ∧ (p ++ r).filter (fun a => decide (a ∈ s.caps)) = p' ++ r' := by
  induction hs with
  | refl =>
    intro p r h
    exact ⟨p, r, h, List.filter_eq_self.2 fun a ha => by simpa using h.good.2.2 a ha⟩
  | child c i hsub ih =>
    intro p r h
    cases h with
    | node _ ps rs used rest q r hc hdis hsplit hq hr hu hre hmem =>
      obtain ⟨p', r', h1, h2⟩ := ih (hc i)
      refine ⟨p', r', h1, ?_⟩
      rw [← h2]
      have self : ∀ j, (ps j).filter (fun a => decide (a ∈ (c i).caps)) = if j = i then ps i else [] := by
        intro j
        split
        · next hj =>
          subst hj
          refine List.filter_eq_self.2 fun a ha => ?_
          simpa using (hc j).good.2.2 a (by simp [ha])
        · next hj =>
          refine List.filter_eq_nil_iff.2 fun a ha => ?_
          simpa using hdis j i hj a ((hc j).good.2.2 a (by simp [ha]))
      have key : (ps 0 ++ ps 1 ++ ps 2 ++ ps 3 ++ q ++ r).filter (fun a => decide (a ∈ (c i).caps)) = ps i ++ rs i := by
        simp only [List.filter_append, self, hu, hre, hsplit i, List.append_assoc]
        fin_cases i <;> simp
      rw [← key, List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases ha : a ∈ s.caps
      · simp [ha, hsub.caps_sub a ha]
      · simp [ha]

/-- **Lemma B.4** (line 692). In the ranked order of a time face, restricted to any dyadic tile `s` of it, every prefix
sum, in this order or in its reverse, is at most `|net_s| + 1`. -/
theorem B_4 {s t : CapTree α} (hs : Sub s t) {p r : List α} (h : Ranked v t p r) (l₁ l₂ : List α)
    (hl : (p ++ r).filter (fun a => decide (a ∈ s.caps)) = l₁ ++ l₂) :
    |(l₁.map v).sum| ≤ |(((p ++ r).filter fun a => decide (a ∈ s.caps)).map v).sum| + 1 ∧
    |(l₂.map v).sum| ≤ |(((p ++ r).filter fun a => decide (a ∈ s.caps)).map v).sum| + 1 := by
  obtain ⟨p', r', h1, h2⟩ := h.restrict hs
  rw [h2] at hl ⊢
  exact prefix_bound h1.good.1 h1.good.2.1 l₁ l₂ hl

/-- alternate two lists of equal length -/
def il : List α → List α → List α
  | a :: P, b :: N => a :: b :: il P N
  | _, _ => []

theorem il_blocks : ∀ P N : List α, (∀ a ∈ P, v a = 1) → (∀ a ∈ N, v a = -1) → Blocks v (il P N)
  | a :: P, b :: N, h1, h2 => .pair a b _ (Or.inl (h1 a (by simp))) (by rw [h1 a (by simp), h2 b (by simp)])
      (il_blocks P N (fun x hx => h1 x (by simp [hx])) fun x hx => h2 x (by simp [hx]))
  | [], _, _, _ => by simp only [il]; exact .nil
  | _ :: _, [], _, _ => by simp only [il]; exact .nil

theorem il_perm : ∀ P N : List α, P.length = N.length → (il P N).Perm (P ++ N)
  | a :: P, b :: N, h => by
    simp only [il, List.cons_append]
    refine List.Perm.cons a ?_
    exact ((il_perm P N (by simpa using h)).cons b).trans List.perm_middle.symm
  | [], [], _ => by simp [il]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem il_filter (f : α → Bool) : ∀ P N : List α, P.length = N.length →
    ((∀ b ∈ N, f b = false) → (il P N).filter f = P.filter f) ∧
    ((∀ b ∈ P, f b = false) → (il P N).filter f = N.filter f)
  | a :: P, b :: N, h => by
    have ih := il_filter f P N (by simpa using h)
    constructor <;> intro h1
    · have h2 := h1 b (by simp)
      simp only [il, List.filter_cons, h2, Bool.false_eq_true, if_false, ih.1 fun x hx => h1 x (by simp [hx])]
    · have h2 := h1 a (by simp)
      simp only [il, List.filter_cons, h2, Bool.false_eq_true, if_false, ih.2 fun x hx => h1 x (by simp [hx])]
  | [], [], _ => by simp [il]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- children of a node have no cap in common -/
inductive CapTree.Dis : CapTree α → Prop
  | leaf (l) : Dis (.leaf l)
  | node (c : Fin 4 → CapTree α) : (∀ i, Dis (c i)) → (∀ i j, i ≠ j → ∀ a ∈ (c i).caps, a ∉ (c j).caps) → Dis (.node c)

/-- **The rank rule can always be carried out** (so Lemma B.4 is not vacuous). -/
theorem exists_ranked {t : CapTree α} (hd : t.Dis) : (∀ a ∈ t.caps, v a = 0 ∨ v a = 1 ∨ v a = -1) →
    ∃ p r, Ranked v t p r := by
  -- pairing of a positive and a negative list
  have pairing : ∀ P N : List α, (∀ a ∈ P, v a = 1) → (∀ a ∈ N, v a = -1) →
      ∃ q r : List α, Blocks v q ∧ OneSigned v r ∧ (q ++ r).Perm (P ++ N) ∧
        ∀ f : α → Bool, ((∀ b ∈ N, f b = false) → q.filter f ++ r.filter f = P.filter f) ∧
          ((∀ b ∈ P, f b = false) → q.filter f ++ r.filter f = N.filter f) := by
    intro P N hP hN
    let m := min P.length N.length
    have hl : (P.take m).length = (N.take m).length := by simp [m]
    refine ⟨il (P.take m) (N.take m), P.drop m ++ N.drop m,
      il_blocks _ _ (fun a ha => hP a (List.mem_of_mem_take ha)) (fun a ha => hN a (List.mem_of_mem_take ha)),
      ?_, ?_, fun f => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases le_total P.length N.length with h | h
      · refine Or.inr ?_
        rw [List.drop_eq_nil_of_le (show P.length ≤ m by simp [m, h]), List.nil_append]
        exact fun a ha => hN a (List.mem_of_mem_drop ha)
      · refine Or.inl ?_
        rw [List.drop_eq_nil_of_le (show N.length ≤ m by simp [m, h]), List.append_nil]
        exact fun a ha => hP a (List.mem_of_mem_drop ha)
    · refine ((il_perm _ _ hl).append_right _).trans ?_
      rw [List.perm_iff_count]
      intro a
      have e1 := congrArg (List.count a) (List.take_append_drop m P)
      have e2 := congrArg (List.count a) (List.take_append_drop m N)
      simp only [List.count_append] at e1 e2 ⊢
      omega
    · have h1 : (N.drop m).filter f = [] := List.filter_eq_nil_iff.2 fun a ha => by
        simp [h a (List.mem_of_mem_drop ha)]
      rw [(il_filter f _ _ hl).1 fun b hb => h b (List.mem_of_mem_take hb), List.filter_append, h1,
        List.append_nil, ← List.filter_append, List.take_append_drop]
    · have h1 : (P.drop m).filter f = [] := List.filter_eq_nil_iff.2 fun a ha => by
        simp [h a (List.mem_of_mem_drop ha)]
      rw [(il_filter f _ _ hl).2 fun b hb => h b (List.mem_of_mem_take hb), List.filter_append, h1,
        List.nil_append, ← List.filter_append, List.take_append_drop]
  induction hd with
  | leaf l =>
    intro hv
    simp only [CapTree.caps] at hv
    obtain ⟨q, r, h1, h2, h3, _⟩ := pairing (l.filter fun a => decide (v a = 1)) (l.filter fun a => decide (v a = -1))
      (fun a ha => by simpa using (List.mem_filter.1 ha).2) (fun a ha => by simpa using (List.mem_filter.1 ha).2)
    have hz : ∀ l : List α, (∀ a ∈ l, v a = 0) → Blocks v l := by
      intro l; induction l with
      | nil => exact fun _ => .nil
      | cons a l ih => exact fun h => .zero a l (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine ⟨(l.filter fun a => decide (v a = 0)) ++ q, r, .leaf _ _ _ ?_ ((hz _ fun a ha => by
      simpa using (List.mem_filter.1 ha).2).append h1) h2⟩
    rw [List.append_assoc]
    refine (h3.append_left _).trans ?_
    rw [List.perm_iff_count]
    intro a
    have cf : ∀ z : ℤ, List.count a (l.filter fun a => decide (v a = z)) = if v a = z then List.count a l else 0 := by
      intro z
      split
      · next h => exact List.count_filter (by simpa using h)
      · next h => exact List.count_eq_zero.2 fun hm => h (by simpa using (List.mem_filter.1 hm).2)
    simp only [List.count_append, cf]
    by_cases ha : a ∈ l
    · rcases hv a ha with h | h | h <;> simp [h]
    · simp [List.count_eq_zero.2 ha]
  | node c _ hdis ih =>
    intro hv
    have ih' : ∀ i, ∃ p r, Ranked v (c i) p r := fun i => ih i fun a ha => hv a (CapTree.mem_node.2 ⟨i, ha⟩)
    choose ps rs hr using ih'
    classical
    let pos : Fin 4 → Prop := fun i => ∀ a ∈ rs i, v a = 1
    let A : Fin 4 → List α := fun i => if pos i then rs i else []
    let B : Fin 4 → List α := fun i => if pos i then [] else rs i
    have hB : ∀ i, ∀ a ∈ B i, v a = -1 := by
      intro i a ha
      by_cases hp : pos i
      · simp [B, hp] at ha
      · simp only [B, hp, if_false] at ha
        exact ((hr i).good.2.1.resolve_left hp) a ha
    have hA : ∀ i, ∀ a ∈ A i, v a = 1 := by
      intro i a ha
      by_cases hp : pos i
      · simp only [A, hp, if_true] at ha; exact hp a ha
      · simp [A, hp] at ha
    have mA : ∀ i, ∀ a ∈ A i, a ∈ (c i).caps := fun i a ha => by
      by_cases hp : pos i
      · simp only [A, hp, if_true] at ha; exact (hr i).good.2.2 a (by simp [ha])
      · simp [A, hp] at ha
    have mB : ∀ i, ∀ a ∈ B i, a ∈ (c i).caps := fun i a ha => by
      by_cases hp : pos i
      · simp [B, hp] at ha
      · simp only [B, hp, if_false] at ha; exact (hr i).good.2.2 a (by simp [ha])
    let P := A 0 ++ A 1 ++ A 2 ++ A 3
    let N := B 0 ++ B 1 ++ B 2 ++ B 3
    have inP : ∀ a ∈ P, ∃ i, a ∈ A i := by
      intro a ha; simp only [P, List.mem_append] at ha
      rcases ha with ((h | h) | h) | h <;> exact ⟨_, h⟩
    have inN : ∀ a ∈ N, ∃ i, a ∈ B i := by
      intro a ha; simp only [N, List.mem_append] at ha
      rcases ha with ((h | h) | h) | h <;> exact ⟨_, h⟩
    obtain ⟨q, r, h1, h2, h3, h4⟩ := pairing P N
      (fun a ha => by obtain ⟨i, hi⟩ := inP a ha; exact hA i a hi)
      (fun a ha => by obtain ⟨i, hi⟩ := inN a ha; exact hB i a hi)
    have filt : ∀ (D : Fin 4 → List α), (∀ i, ∀ a ∈ D i, a ∈ (c i).caps) → ∀ i,
        (D 0 ++ D 1 ++ D 2 ++ D 3).filter (fun a => decide (a ∈ (c i).caps)) = D i := by
      intro D hD i
      have self : ∀ j, (D j).filter (fun a => decide (a ∈ (c i).caps)) = if j = i then D i else [] := by
        intro j
        split
        · next hj =>
          subst hj
          exact List.filter_eq_self.2 fun a ha => by simpa using hD j a ha
        · next hj =>
          exact List.filter_eq_nil_iff.2 fun a ha => by simpa using hdis j i hj a (hD j a ha)
      simp only [List.filter_append, self]
      fin_cases i <;> simp
    refine ⟨_, r, .node c ps rs (fun i => q.filter fun a => decide (a ∈ (c i).caps))
      (fun i => r.filter fun a => decide (a ∈ (c i).caps)) q r hr hdis (fun i => ?_) h1 h2
      (fun _ => rfl) (fun _ => rfl) (fun a ha => ?_)⟩
    · by_cases hp : pos i
      · rw [(h4 fun a => decide (a ∈ (c i).caps)).1, filt A mA i]
        · simp [A, hp]
        · intro b hb
          obtain ⟨j, hj⟩ := inN b hb
          have hji : j ≠ i := by rintro rfl; simp [B, hp] at hj
          simpa using hdis j i hji b (mB j b hj)
      · rw [(h4 fun a => decide (a ∈ (c i).caps)).2, filt B mB i]
        · simp [B, hp]
        · intro b hb
          obtain ⟨j, hj⟩ := inP b hb
          have hji : j ≠ i := by rintro rfl; simp [A, hp] at hj
          simpa using hdis j i hji b (mA j b hj)
    · rcases List.mem_append.1 (h3.mem_iff.1 ha) with h | h
      · obtain ⟨i, hi⟩ := inP a h; exact ⟨i, mA i a hi⟩
      · obtain ⟨i, hi⟩ := inN a h; exact ⟨i, mB i a hi⟩
end ranked

/-! ## Stocks: line 3246 and line 3149 -/

/-- On a time face, `|net_P| ≤ |N_P - ν|P|| + |F_P| + n_P` (line 3246); without added actions this is the last step of
Lemma B.4. -/
theorem net_caps (P : Params) (Q : Box) (lam : Record) (T : Tile) (hT : T.f.temporal = true)
    (hhalf : ∀ a ∈ lam.acts, a.kind = .half → a.f.temporal = false)
    (hpin : ∀ a ∈ lam.added, pinMove a.u.a a.u.a' = true) :
    |((sumDn ((onTile Q lam T).filter fun a => a.kind = .cap) : ℤ) : ℝ)| ≤
      |(NP Q (if T.f = .tlo then lam.wlo else lam.whi) T : ℝ) - P.ν * (T.sites Q).card| +
        |flux P Q lam T| + nAdded Q lam T := by
  classical
  have hon : ∀ a ∈ onTile Q lam T, a ∈ lam.acts ∧ a.f = T.f := fun a ha => by
    unfold onTile at ha
    have := List.mem_filter.1 ha
    exact ⟨this.1, (by simpa using this.2 : a.f = T.f ∧ _).1⟩
  have h1 : ∀ l : List Action, (∀ a ∈ l, a ∈ lam.acts ∧ a.f = T.f) →
      sumDn l = sumDn (l.filter fun a => a.kind = .cap) + sumDn (l.filter fun a => a.kind = .added) ∧
      |sumDn (l.filter fun a => a.kind = .added)| ≤ ((l.filter fun a => a.kind = .added).length : ℤ) := by
    intro l
    induction l with
    | nil => intro _; simp [sumDn]
    | cons a l ih =>
      intro hl
      obtain ⟨i1, i2⟩ := ih fun b hb => hl b (by simp [hb])
      obtain ⟨m1, m2⟩ := hl a (by simp)
      unfold sumDn at i1 i2 ⊢
      cases hk : a.kind with
      | half => have := hhalf a m1 hk; rw [m2, hT] at this; exact absurd this (by simp)
      | cap =>
        have e0 : decide (Kind.cap = Kind.added) = false := by decide
        simp only [List.filter_cons, hk, decide_true, if_true, List.map_cons, List.sum_cons, e0,
          Bool.false_eq_true, if_false]
        exact ⟨by rw [i1]; ring, i2⟩
      | added =>
        have h3 : |a.u.dn| ≤ 1 := by
          have := hpin a (List.mem_filter.2 ⟨m1, by simpa using hk⟩)
          revert this; unfold Unit1.dn
          cases a.u.a <;> cases a.u.a' <;> simp [pinMove, Letter.n]
        simp only [List.filter_cons, hk, decide_true, if_true, List.map_cons, List.sum_cons, List.length_cons]
        have e0 : decide (Kind.added = Kind.cap) = false := by decide
        simp only [e0, Bool.false_eq_true, if_false]
        refine ⟨by rw [i1]; ring, ?_⟩
        have := abs_add_le a.u.dn ((l.filter fun a => a.kind = .added).map fun a => a.u.dn).sum
        push_cast; linarith
  obtain ⟨e1, e2⟩ := h1 _ hon
  have e2' : |((sumDn ((onTile Q lam T).filter fun a => a.kind = .added) : ℤ) : ℝ)| ≤ nAdded Q lam T := by
    unfold nAdded; exact_mod_cast e2
  have e1' : ((sumDn (onTile Q lam T) : ℤ) : ℝ) = _ := congrArg _ e1
  push_cast at e1'
  set C : ℝ := ((sumDn ((onTile Q lam T).filter fun a => a.kind = .cap) : ℤ) : ℝ)
  set A : ℝ := ((sumDn ((onTile Q lam T).filter fun a => a.kind = .added) : ℤ) : ℝ)
  obtain ⟨f, j, k1, k2⟩ := T
  cases f <;> simp [Face.temporal] at hT
  all_goals
    simp only [flux, reduceCtorEq, if_true, if_false]
    rw [e1']
    rw [abs_le] at e2'
    set N : ℝ := (NP Q _ _ : ℝ) - _
  · have a1 := neg_abs_le N; have a2 := le_abs_self N
    have a3 := neg_abs_le (-N - (C + A)); have a4 := le_abs_self (-N - (C + A))
    rw [abs_le]; constructor <;> linarith
  · have a1 := neg_abs_le N; have a2 := le_abs_self N
    have a3 := neg_abs_le (N - (C + A)); have a4 := le_abs_self (N - (C + A))
    rw [abs_le]; constructor <;> linarith

/-- With the doubled tolerances of D.17 and (Q): `|net_P| + 1 ≤ 5h₀r² + 1`, the figure of line 3246. -/
theorem net_caps_D17 (h₀ B r N F n net : ℝ) (h0 : 0 < h₀) (hB : 0 < B) (hBr : B ≤ r) (hD1 : 3 / B ^ 2 ≤ h₀ / 4)
    (hN : |N| ≤ 2 * h₀ * r ^ 2) (hF : |F| ≤ 2 * h₀ * r ^ 2) (hn : n ≤ h₀ / 4 * r ^ 2 + 1)
    (hnet : |net| ≤ |N| + |F| + n) : |net| + 1 ≤ 5 * h₀ * r ^ 2 + 1 := by
  have h1 : 3 ≤ h₀ / 4 * B ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hD1
  have h2 : B ^ 2 ≤ r ^ 2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ h₀ / 4)
  linarith

/-- **Added actions in a terminal** (line 3246): by (Q) and (D1) any set of added actions lying over at most three tiles
of width `r ≥ 𝖡` changes the count by at most `h₀r²`. -/
theorem added_stock (P : Params) (Q : Box) (lam : Record) (hQ : CondQ P Q lam)
    (hpin : ∀ a ∈ lam.added, pinMove a.u.a a.u.a' = true) (h0 : 0 < P.h₀) (r : ℝ) (hB : 0 < (P.B : ℝ))
    (hBr : (P.B : ℝ) ≤ r) (hD1 : 3 / (P.B : ℝ) ^ 2 ≤ P.h₀ / 4) (Ts : Finset Tile) (hTs : Ts ⊆ allTiles P.B Q)
    (h3 : #Ts ≤ 3) (hw : ∀ T ∈ Ts, T.width Q = r) (L : List Action) (hL : L.Sublist lam.acts)
    (hLk : ∀ a ∈ L, a.kind = .added) (hLt : ∀ a ∈ L, ∃ T ∈ Ts, a.f = T.f ∧ a.foot ∈ T.region Q) :
    |((sumDn L : ℤ) : ℝ)| ≤ P.h₀ * r ^ 2 := by
  classical
  have h1 : 3 ≤ P.h₀ / 4 * (P.B : ℝ) ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hD1
  have h2 : (P.B : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ P.h₀ / 4)
  -- at most one unit per action
  have a1 : ∀ l : List Action, (∀ a ∈ l, |a.u.dn| ≤ 1) → |sumDn l| ≤ (l.length : ℤ) := by
    intro l
    induction l with
    | nil => intro _; simp [sumDn]
    | cons a l ih =>
      intro h
      have i1 := ih fun b hb => h b (by simp [hb])
      have i2 := h a (by simp)
      unfold sumDn at i1 ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := abs_add_le a.u.dn (l.map fun a => a.u.dn).sum
      push_cast; linarith
  have a2 : |sumDn L| ≤ (L.length : ℤ) := a1 L fun a ha => by
    have := hpin a (List.mem_filter.2 ⟨hL.subset ha, by simpa using hLk a ha⟩)
    revert this; unfold Unit1.dn
    cases a.u.a <;> cases a.u.a' <;> simp [pinMove, Letter.n]
  -- each action is counted on some tile
  have a3 : L.length ≤ ∑ T ∈ Ts, nAdded Q lam T := by
    have b1 : L.length ≤ ∑ T ∈ Ts, (L.filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q).length := by
      have : ∀ l : List Action, (∀ a ∈ l, ∃ T ∈ Ts, a.f = T.f ∧ a.foot ∈ T.region Q) →
          l.length ≤ ∑ T ∈ Ts, (l.filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q).length := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro h
          obtain ⟨T, hT, hT'⟩ := h a (by simp)
          have i1 := ih fun b hb => h b (by simp [hb])
          rw [← add_sum_erase _ _ hT] at i1 ⊢
          have i2 : ((a :: l).filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q).length =
              (l.filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q).length + 1 := by
            rw [List.filter_cons, if_pos (by simpa using hT')]; rfl
          have i3 : ∑ T ∈ Ts.erase T, (l.filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q).length ≤
              ∑ T ∈ Ts.erase T, ((a :: l).filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q).length :=
            sum_le_sum fun T' _ => ((List.sublist_cons_self a l).filter _).length_le
          rw [i2, List.length_cons]; omega
      exact this L hLt
    refine b1.trans (sum_le_sum fun T _ => ?_)
    unfold nAdded onTile
    refine List.Sublist.length_le ?_
    rw [List.filter_filter]
    have : (L.filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q) =
        L.filter fun a => decide (a.kind = .added) && decide (a.f = T.f ∧ a.foot ∈ T.region Q) :=
      List.filter_congr fun a ha => by simp [hLk a ha]
    rw [this]
    exact hL.filter _
  have a4 : ((∑ T ∈ Ts, nAdded Q lam T : ℕ) : ℝ) ≤ 3 * (P.h₀ / 4 * r ^ 2 + 1) := by
    push_cast
    have : ∑ T ∈ Ts, (nAdded Q lam T : ℝ) ≤ ∑ T ∈ Ts, (P.h₀ / 4 * r ^ 2 + 1) :=
      sum_le_sum fun T hT => by have := hQ T (hTs hT); rwa [hw T hT] at this
    refine this.trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (#Ts : ℝ) ≤ 3 := by exact_mod_cast h3
    have : 0 ≤ P.h₀ / 4 * r ^ 2 + 1 := by positivity
    nlinarith
  have a5 : |((sumDn L : ℤ) : ℝ)| ≤ ((∑ T ∈ Ts, nAdded Q lam T : ℕ) : ℝ) := by exact_mod_cast a2.trans (by exact_mod_cast a3)
  nlinarith

/-- **The stock bound of D.8′** (line 3246, doubled tolerances). `N0` initial count, `la, lb` lateral prefixes, `c` cap
prefix, `ad` added actions, `st` the standard terms (bounded by `0.05M` "for small tolerances", including the initial
count when the initial face is standard). The raw part is at most `0.07M`, so the count stays within `0.15M` of `M`: (D4). -/
theorem D_8'_stock (h₀ ν M B r N0 la lb c ad st N : ℝ) (h0 : 0 < h₀) (h1 : h₀ ≤ 1 / 400) (h2 : |ν - 1| ≤ 1 / 400)
    (hB : 0 < B) (hBr : B ≤ r) (hD1 : 3 / B ^ 2 ≤ h₀ / 4) (hM : r ^ 2 / 2 ≤ M)
    (hN0 : |N0 - ν * M| ≤ 2 * h₀ * r ^ 2) (hla : |la| ≤ 2 * h₀ * r ^ 2) (hlb : |lb| ≤ 2 * h₀ * r ^ 2)
    (hc : |c| ≤ 5 * h₀ * r ^ 2 + 1) (had : |ad| ≤ h₀ * r ^ 2) (hst : |st| ≤ 5 / 100 * M)
    (hN : N = N0 + la + lb + c + ad + st) :
    |N0 + la + lb + c + ad - M| ≤ 7 / 100 * M ∧ |N - M| ≤ 12 / 100 * M ∧ 85 / 100 * M ≤ N ∧ N ≤ 115 / 100 * M := by
  have e1 : 3 ≤ h₀ / 4 * B ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hD1
  have e2 : B ^ 2 ≤ r ^ 2 := by gcongr
  have e3 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ h₀ / 4)
  have e4 : h₀ * r ^ 2 ≤ 1 / 400 * r ^ 2 := by gcongr
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg r]
  rw [abs_le] at *
  have e5 : (ν - 1) * M ≤ 1 / 400 * M := by gcongr; exact h2.2
  have e6 : -(1 / 400) * M ≤ (ν - 1) * M := by gcongr; exact h2.1
  subst hN
  refine ⟨⟨by linarith, by linarith⟩, ?_, by linarith, by linarith⟩
  rw [abs_le]; constructor <;> linarith

/-- **The inventory of Theorem D.4** (line 3149): with the constants of (D1) the bound is `0.1M`. -/
theorem D_4_inventory (h₀ ν M s d : ℝ) (h0 : 0 < h₀) (h1 : h₀ ≤ 1 / 400) (h2 : |ν - 1| ≤ 1 / 400)
    (hM : s ^ 2 / 2 ≤ M) (hs : 1000 ≤ s ^ 2)
    (hd : |d| ≤ h₀ * s ^ 2 + |ν - 1| * M + 4 * h₀ * s ^ 2 + 2 * (2 * h₀ * s ^ 2 + 1) + 6 * h₀ * s ^ 2) :
    |d| ≤ 1 / 10 * M := by
  have e4 : h₀ * s ^ 2 ≤ 1 / 400 * s ^ 2 := by gcongr
  have hM0 : 0 ≤ M := by linarith
  have e5 : |ν - 1| * M ≤ 1 / 400 * M := by gcongr
  linarith

/-! ## Four-way splits and condition (Q) (D.19, D.20) -/

/-- repeated splits of `n` into four parts by floors and ceilings: numbers on all descendants of a tile -/
structure Split (n : ℕ) (x : ℕ → ℕ × ℕ → ℕ) : Prop where
  root : x 0 (0, 0) = n
  sum : ∀ i k, x i k = ∑ c, x (i + 1) (kid k c)
  part : ∀ i k c, x i k / 4 ≤ x (i + 1) (kid k c) ∧ x (i + 1) (kid k c) ≤ (x i k + 3) / 4

theorem kid_surj (k : ℕ × ℕ) : ∃ c : Fin 4, kid (k.1 / 2, k.2 / 2) c = k :=
  ⟨⟨2 * (k.1 % 2) + k.2 % 2, by omega⟩, by obtain ⟨a, b⟩ := k; simp only [kid, Prod.mk.injEq]; omega⟩

/-- "a descendant receives within `C` of its area fraction" (line 3482): within `1`. -/
theorem split_bound {n : ℕ} {x : ℕ → ℕ × ℕ → ℕ} (h : Split n x) : ∀ i k, k.1 < 2 ^ i → k.2 < 2 ^ i →
    n < 4 ^ i * (x i k + 1) ∧ 4 ^ i * x i k < n + 4 ^ i
  | 0, (a, b), h1, h2 => by
    simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2
    rw [h.root]; simp
  | i + 1, k, h1, h2 => by
    rw [pow_succ] at h1 h2
    obtain ⟨c, hc⟩ := kid_surj k
    have h3 := split_bound h i (k.1 / 2, k.2 / 2) (by simp only; omega) (by simp only; omega)
    have h4 := h.part i (k.1 / 2, k.2 / 2) c
    rw [hc] at h4
    set y := x i (k.1 / 2, k.2 / 2)
    set z := x (i+1) k
    have hp : 0 < 4 ^ i := by positivity
    have h5 : y + 1 ≤ 4 * (z + 1) := by omega
    have h6 : 4 * z ≤ y + 3 := by omega
    have h7 := Nat.mul_le_mul_left (4 ^ i) h5
    have h8 := Nat.mul_le_mul_left (4 ^ i) h6
    rw [pow_succ]
    constructor <;> nlinarith

/-- such splits exist (so `Split` is not vacuous) -/
theorem split_exists (n : ℕ) : ∃ x, Split n x := by
  have h : ∀ m : ℕ, ∃ s : Fin 4 → ℕ, ∑ c, s c = m ∧ ∀ c, m / 4 ≤ s c ∧ s c ≤ (m + 3) / 4 := fun m =>
    ⟨fun c => (m + c.val) / 4, by simp only [Fin.sum_univ_four]; simp; omega, fun c => by
      have := c.2; simp only; constructor <;> omega⟩
  choose s h1 h2 using h
  let bit : ℕ × ℕ → Fin 4 := fun k => ⟨2 * (k.1 % 2) + k.2 % 2, by omega⟩
  let x : ℕ → ℕ × ℕ → ℕ := fun j => Nat.rec (fun _ => n) (fun _ r k => s (r (k.1/2, k.2/2)) (bit k)) j
  have hx : ∀ i k c, x (i+1) (kid k c) = s (x i k) c := by
    rintro i ⟨a, b⟩ ⟨c, hc⟩
    change s (x i ((kid (a, b) ⟨c, hc⟩).1/2, (kid (a, b) ⟨c, hc⟩).2/2)) (bit (kid (a, b) ⟨c, hc⟩)) = _
    have e1 : ((kid (a, b) ⟨c, hc⟩).1/2, (kid (a, b) ⟨c, hc⟩).2/2) = (a, b) := by
      simp only [kid, Prod.mk.injEq]; omega
    have e2 : bit (kid (a, b) ⟨c, hc⟩) = ⟨c, hc⟩ := by simp only [kid, bit, Fin.mk.injEq]; omega
    rw [e1, e2]
  exact ⟨x, rfl, fun i k => by simp only [hx, h1], fun i k c => by rw [hx]; exact h2 _ c⟩

/-- **Condition (Q) for the adjusted records of D.19 and D.20** (lines 3492, 3507). If every tile of the level `j₀` carries
at most `κ_ad r²` added actions, and below it the numbers are produced by four-way splits, then (Q) holds on all levels.
In D.19 the hypothesis is `C_ϱ a ≤ κ_ad`, in D.20 `C_{M₀} a ≤ κ_ad`. -/
theorem condQ_of_split (P : Params) {Q : Box} (hQ : Q.OnLattice) (lam : Record) (h0 : 0 ≤ P.h₀) (j₀ : ℕ)
    (htop : ∀ f, ∀ k : ℕ × ℕ, k.1 < 2 ^ j₀ → k.2 < 2 ^ j₀ →
      (nAdded Q lam ⟨f, j₀, k.1, k.2⟩ : ℝ) ≤ κad P * (Q.s / 2 ^ j₀) ^ 2)
    (hsplit : ∀ f j, j₀ ≤ j → ∀ k : ℕ × ℕ, k.1 < 2 ^ j → k.2 < 2 ^ j → ∀ c,
      nAdded Q lam ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ ≤ (nAdded Q lam ⟨f, j, k.1, k.2⟩ + 3) / 4) :
    CondQ P Q lam := by
  have hκ : 0 ≤ κad P := by unfold κad; linarith
  -- above the level `j₀`
  have up' : ∀ i j, j + i = j₀ → ∀ f, ∀ k : ℕ × ℕ, k.1 < 2 ^ j → k.2 < 2 ^ j →
      (nAdded Q lam ⟨f, j, k.1, k.2⟩ : ℝ) ≤ κad P * (Q.s / 2 ^ j) ^ 2 := by
    intro i
    induction i with
    | zero => intro j hj; rw [add_zero] at hj; subst hj; exact htop
    | succ i ih =>
      intro j hj f k h1 h2
      rw [nAdded_kids hQ]
      push_cast
      have : ∀ c : Fin 4, (nAdded Q lam ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ : ℝ) ≤
          κad P * (Q.s / 2 ^ (j+1)) ^ 2 := fun c =>
        ih (j+1) (by omega) f (kid k c) (by have := c.2; simp only [kid, pow_succ]; omega)
          (by have := c.2; simp only [kid, pow_succ]; omega)
      refine (sum_le_sum fun c _ => this c).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ 2 j]
      push_cast; field_simp; ring
  -- below it
  have down : ∀ i, ∀ f, ∀ k : ℕ × ℕ, k.1 < 2 ^ (j₀ + i) → k.2 < 2 ^ (j₀ + i) →
      (nAdded Q lam ⟨f, j₀ + i, k.1, k.2⟩ : ℝ) ≤ κad P * (Q.s / 2 ^ (j₀ + i)) ^ 2 + 1 := by
    intro i
    -- sharper form, with the ancestor fixed: `4^i (x-1) < n`
    have main : ∀ i, ∀ f, ∀ k : ℕ × ℕ, k.1 < 2 ^ (j₀ + i) → k.2 < 2 ^ (j₀ + i) →
        (4 : ℝ) ^ i * ((nAdded Q lam ⟨f, j₀ + i, k.1, k.2⟩ : ℝ) - 1) ≤ κad P * (Q.s / 2 ^ j₀) ^ 2 := by
      intro i
      induction i with
      | zero => intro f k h1 h2; have := htop f k h1 h2; simp only [pow_zero, one_mul, add_zero]; linarith
      | succ i ih =>
        intro f k h1 h2
        rw [← add_assoc, pow_succ] at h1 h2
        obtain ⟨c, hc⟩ := kid_surj k
        have h3 := ih f (k.1 / 2, k.2 / 2) (by simp only; omega) (by simp only; omega)
        have h4 := hsplit f (j₀ + i) (by omega) (k.1 / 2, k.2 / 2) (by simp only; omega) (by simp only; omega) c
        rw [hc] at h4
        have h5 : 4 * nAdded Q lam ⟨f, j₀ + i + 1, k.1, k.2⟩ ≤ nAdded Q lam ⟨f, j₀ + i, k.1 / 2, k.2 / 2⟩ + 3 := by
          simp only at h4; omega
        have h6 : (4 : ℝ) * nAdded Q lam ⟨f, j₀ + i + 1, k.1, k.2⟩ ≤ nAdded Q lam ⟨f, j₀ + i, k.1 / 2, k.2 / 2⟩ + 3 := by
          exact_mod_cast h5
        have hp : (0 : ℝ) < 4 ^ i := by positivity
        rw [← add_assoc, pow_succ]
        simp only at h3
        have h7 := mul_le_mul_of_nonneg_left h6 hp.le
        nlinarith
    intro f k h1 h2
    have h3 := main i f k h1 h2
    have hp : (0 : ℝ) < 4 ^ i := by positivity
    have e : κad P * (Q.s / 2 ^ (j₀ + i)) ^ 2 = κad P * (Q.s / 2 ^ j₀) ^ 2 / 4 ^ i := by
      have : (4 : ℝ) ^ i = (2 ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, pow_add]; field_simp
    rw [e, ← sub_le_iff_le_add, le_div_iff₀ hp]; linarith
  intro T hT
  simp only [allTiles, mem_biUnion, tilesAt, mem_image, mem_product, mem_range, mem_univ, true_and] at hT
  obtain ⟨j, _, ⟨f, k1, k2⟩, ⟨h1, h2⟩, rfl⟩ := hT
  simp only [Tile.width]
  rcases le_total j j₀ with hj | hj
  · have := up' (j₀ - j) j (by omega) f (k1, k2) h1 h2
    simp only at this; linarith
  · have := down (j - j₀) f (k1, k2) (by rw [Nat.add_sub_cancel' hj]; exact h1) (by rw [Nat.add_sub_cancel' hj]; exact h2)
    rw [Nat.add_sub_cancel' hj] at this; exact this

/-- "at most one pin per elementary tile (for large `D`)": as soon as `n ≤ 4^i`. -/
theorem split_le_one {n : ℕ} {x : ℕ → ℕ × ℕ → ℕ} (h : Split n x) (i : ℕ) (hn : n ≤ 4 ^ i) (k : ℕ × ℕ)
    (h1 : k.1 < 2 ^ i) (h2 : k.2 < 2 ^ i) : x i k ≤ 1 := by
  have h3 := (split_bound h i k h1 h2).2
  by_contra hc
  have h4 := Nat.mul_le_mul_left (4 ^ i) (show 2 ≤ x i k by omega)
  omega

/-- **D.20, nonintegral centre** (line 3507): the fluxes of the coarse list are rounded to integers with total `m`; residual
at most one per square, number of pins at most `∑|F| + #squares`. -/
theorem D_20_round {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ) (m : ℤ) (h : ∑ i ∈ s, F i = m) :
    ∃ n : ι → ℤ, ∑ i ∈ s, n i = m ∧ (∀ i ∈ s, |F i - n i| ≤ 1) ∧
      ((∑ i ∈ s, |n i| : ℤ) : ℝ) ≤ ∑ i ∈ s, |F i| + #s := by
  obtain ⟨n, h1, h2⟩ := round_sum s F m h
  have h3 : ∀ i ∈ s, |F i - n i| ≤ 1 := fun i hi => by
    rw [abs_sub_comm]; exact abs_sub_le_one_of_floor_or_ceil (h1 i hi)
  refine ⟨n, h2, h3, ?_⟩
  push_cast
  have : (#s : ℝ) = ∑ i ∈ s, (1 : ℝ) := by simp
  rw [this, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h4 := abs_sub_abs_le_abs_sub (n i : ℝ) (F i)
  have h5 := h3 i hi
  rw [abs_sub_comm] at h5; linarith

#print axioms tile_width
#print axioms B_4
#print axioms exists_ranked
#print axioms net_caps
#print axioms added_stock
#print axioms D_8'_stock
#print axioms condQ_of_split
#print axioms split_exists
#print axioms D_20_round
#print axioms xplane_restrict
#print axioms width_diff
#print axioms plane_ideal
#print axioms tile_partition
#print axioms kids_partition
#print axioms flux_kids
#print axioms B11
#print axioms feetOn_of_wf
end FH.Fin
