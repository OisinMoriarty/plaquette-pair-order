/-
FH.QF_Planes: **the shifted mesh of Lemma D.13.1**. Mesh planes `lo, a, a + m, ..., a + (M-2) m, hi` with `a` in the residue class of the phase; elementary planes by halving of every mesh cell `n` times. Widths, and the fact that the elementary
planes of a cube of `2^e` inner mesh cells are its own dyadic planes. No axioms, no `sorry`.
-/
import FH.QF_Data
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- mesh planes -/
def pm {A : Type} [Ring A] (lo hi a m : A) (M i : ℕ) : A := if i = 0 then lo else if i < M then a + ((i - 1 : ℕ) : A) * m else hi
/-- the grid -/
def GG (Q : Box) (o : Site) (a1 a2 : ℤ) (at' : ℝ) (m : ℕ) (M n : ℕ) : Gd where
  M := M
  R := 2 ^ n
  X := fun d k => if d = 0 then xplane o.1 false (pm Q.x1 (Q.x1 + Q.L1) a1 m M (k / 2 ^ n)) (pm Q.x1 (Q.x1 + Q.L1) a1 m M (k / 2 ^ n + 1)) n (k % 2 ^ n)
    else xplane o.2 false (pm Q.x2 (Q.x2 + Q.L2) a2 m M (k / 2 ^ n)) (pm Q.x2 (Q.x2 + Q.L2) a2 m M (k / 2 ^ n + 1)) n (k % 2 ^ n)
  T := fun k => pm Q.t0 Q.t1 at' m M (k / 2 ^ n) + (pm Q.t0 Q.t1 at' m M (k / 2 ^ n + 1) - pm Q.t0 Q.t1 at' m M (k / 2 ^ n)) * ((k % 2 ^ n : ℕ) : ℝ) / 2 ^ n
theorem xp0 (o : ℤ) (up : Bool) (lo hi : ℤ) : ∀ n, xplane o up lo hi n 0 = lo
  | 0 => by simp [xplane]
  | n + 1 => by simp [xplane, xp0 o up lo hi n]
theorem xp1 (o : ℤ) (up : Bool) (lo hi : ℤ) : ∀ n, xplane o up lo hi n (2 ^ n) = hi
  | 0 => by simp [xplane]
  | n + 1 => by
    have e : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; omega
    have e' : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
    rw [xplane, if_pos e, e', xp1 o up lo hi n]
/-- the plane after `k`, in the mesh cell of `k` -/
theorem xsucc (o : ℤ) (p : ℕ → ℤ) (n k : ℕ) : xplane o false (p ((k + 1) / 2 ^ n)) (p ((k + 1) / 2 ^ n + 1)) n ((k + 1) % 2 ^ n) = xplane o false (p (k / 2 ^ n)) (p (k / 2 ^ n + 1)) n (k % 2 ^ n + 1) := by
  have h0 : 0 < 2 ^ n := by positivity
  have hm := Nat.mod_lt k h0
  by_cases h : k % 2 ^ n + 1 = 2 ^ n
  · have e := Nat.div_add_mod k (2 ^ n)
    have e1 : k + 1 = 2 ^ n * (k / 2 ^ n + 1) := by rw [mul_add, mul_one]; omega
    rw [h, xp1, e1, Nat.mul_div_cancel_left _ h0, Nat.mul_mod_right, xp0]
  · have e := Nat.div_add_mod k (2 ^ n)
    have e1 : k + 1 = 2 ^ n * (k / 2 ^ n) + (k % 2 ^ n + 1) := by omega
    have a : (k + 1) / 2 ^ n = k / 2 ^ n := by rw [e1, Nat.mul_add_div h0, Nat.div_eq_of_lt (show k % 2 ^ n + 1 < 2 ^ n by omega), add_zero]
    have b : (k + 1) % 2 ^ n = k % 2 ^ n + 1 := by conv_lhs => rw [e1]
                                                   rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [a, b]
theorem tsucc (p : ℕ → ℝ) (n k : ℕ) : p ((k + 1) / 2 ^ n) + (p ((k + 1) / 2 ^ n + 1) - p ((k + 1) / 2 ^ n)) * (((k + 1) % 2 ^ n : ℕ) : ℝ) / 2 ^ n = p (k / 2 ^ n) + (p (k / 2 ^ n + 1) - p (k / 2 ^ n)) * ((k % 2 ^ n + 1 : ℕ) : ℝ) / 2 ^ n := by
  have h0 : 0 < 2 ^ n := by positivity
  have hm := Nat.mod_lt k h0
  have hr : (2:ℝ) ^ n ≠ 0 := by positivity
  by_cases h : k % 2 ^ n + 1 = 2 ^ n
  · have e := Nat.div_add_mod k (2 ^ n)
    have e1 : k + 1 = 2 ^ n * (k / 2 ^ n + 1) := by rw [mul_add, mul_one]; omega
    rw [h, e1, Nat.mul_div_cancel_left _ h0, Nat.mul_mod_right]; push_cast; field_simp; ring
  · have e := Nat.div_add_mod k (2 ^ n)
    have e1 : k + 1 = 2 ^ n * (k / 2 ^ n) + (k % 2 ^ n + 1) := by omega
    have a : (k + 1) / 2 ^ n = k / 2 ^ n := by rw [e1, Nat.mul_add_div h0, Nat.div_eq_of_lt (show k % 2 ^ n + 1 < 2 ^ n by omega), add_zero]
    have b : (k + 1) % 2 ^ n = k % 2 ^ n + 1 := by conv_lhs => rw [e1]
                                                   rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [a, b]
/-- widths of the mesh cells -/
def Wc3 {A : Type} [Ring A] (p : ℕ → A) (f : A → ℝ) (M : ℕ) (m κ : ℝ) : Prop := ∀ i < M, |f (p (i + 1) - p i) - m| ≤ κ
theorem pm_w {lo hi a : ℝ} {m : ℝ} {M : ℕ} (hM : 2 ≤ M) {κ : ℝ} (κ0 : 0 ≤ κ) (h1 : |(a - lo) - m| ≤ κ) (h2 : |(hi - (a + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ κ) : ∀ i < M, |(pm lo hi a m M (i + 1) - pm lo hi a m M i) - m| ≤ κ := by
  intro i hi'
  unfold pm; rw [if_neg (Nat.succ_ne_zero i)]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [if_pos rfl, if_pos (show 0 + 1 < M by omega)]; simpa using h1
  · rw [if_neg (show ¬ i = 0 by omega), if_pos hi']
    by_cases h : i + 1 < M
    · rw [if_pos h]
      have : ((i + 1 - 1 : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by rw [← Nat.cast_succ]; congr 1; omega
      rw [this]; ring_nf; rwa [abs_zero]
    · rw [if_neg h, show i - 1 = M - 2 by omega]; exact h2
theorem pm_cast (lo hi a m : ℤ) (M i : ℕ) : ((pm lo hi a m M i : ℤ) : ℝ) = pm (lo : ℝ) hi a m M i := by unfold pm; split_ifs <;> push_cast <;> rfl
/-- hypotheses on the first inner planes; `κ` bounds the deviation of the outer cells -/
structure Sh (Q : Box) (o : Site) (a1 a2 : ℤ) (at' : ℝ) (m : ℕ) (M n : ℕ) (κ : ℝ) : Prop where
  M2 : 2 ≤ M
  κ0 : 0 ≤ κ
  bm : b₀ ∣ m
  o1 : (b₀ : ℤ) ∣ Q.x1 - o.1
  o2 : (b₀ : ℤ) ∣ Q.x2 - o.2
  o3 : b₀ ∣ Q.L1
  o4 : b₀ ∣ Q.L2
  c1 : (b₀ : ℤ) ∣ a1 - o.1
  c2 : (b₀ : ℤ) ∣ a2 - o.2
  x1 : |((a1 : ℝ) - Q.x1) - m| ≤ κ ∧ |((Q.x1 : ℝ) + Q.L1 - (a1 + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ κ
  x2 : |((a2 : ℝ) - Q.x2) - m| ≤ κ ∧ |((Q.x2 : ℝ) + Q.L2 - (a2 + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ κ
  tt : |(at' - Q.t0) - m| ≤ κ ∧ |(Q.t1 - (at' + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ κ
  big : κ ≤ 2 ^ n ∧ (8192 : ℝ) ≤ m / 2 ^ n
section
variable {Q : Box} {o : Site} {a1 a2 : ℤ} {at' : ℝ} {m M n : ℕ} {κ : ℝ}
local notation "𝔾" => GG Q o a1 a2 at' m M n
/-- one spatial direction -/
theorem oneX {o lo hi a : ℤ} {m M n : ℕ} {κ : ℝ} (hM : 2 ≤ M) (κ0 : 0 ≤ κ) (bm : b₀ ∣ m) (b1 : (b₀ : ℤ) ∣ lo - o) (b2 : (b₀ : ℤ) ∣ hi - o) (b3 : (b₀ : ℤ) ∣ a - o)
    (x1 : |((a : ℝ) - lo) - m| ≤ κ ∧ |((hi : ℝ) - (a + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ κ) (big : κ ≤ 2 ^ n ∧ (8192 : ℝ) ≤ m / 2 ^ n) {k : ℕ} (hk : k < M * 2 ^ n) :
    |((xplane o false (pm lo hi a m M ((k + 1) / 2 ^ n)) (pm lo hi a m M ((k + 1) / 2 ^ n + 1)) n ((k + 1) % 2 ^ n) - xplane o false (pm lo hi a m M (k / 2 ^ n)) (pm lo hi a m M (k / 2 ^ n + 1)) n (k % 2 ^ n) : ℤ) : ℝ) - m / 2 ^ n| ≤ 257 := by
  have h0 : 0 < 2 ^ n := by positivity
  have hr : (0:ℝ) < 2 ^ n := by positivity
  rw [xsucc o (pm lo hi a m M) n k]
  set i := k / 2 ^ n with hi'
  have iM : i < M := (Nat.div_lt_iff_lt_mul h0).2 hk
  have w := pm_w (lo := (lo:ℝ)) (hi := hi) (a := a) (m := m) hM κ0 x1.1 x1.2 i iM
  have e : ∀ i, ((pm lo hi a m M i : ℤ) : ℝ) = pm (lo:ℝ) hi a m M i := fun i => by rw [pm_cast]; norm_cast
  rw [← e, ← e] at w
  have d : ∀ i, (b₀ : ℤ) ∣ pm lo hi a m M i - o := fun i => by
    unfold pm; split_ifs
    · exact b1
    · have : a + ((i - 1 : ℕ) : ℤ) * m - o = (a - o) + ((i - 1 : ℕ) : ℤ) * m := by ring
      rw [this]; exact dvd_add b3 (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 bm) _)
    · exact b2
  have mk : κ ≤ m := by have := big.2; rw [le_div_iff₀ hr] at this; linarith [big.1]
  have pos : pm lo hi a m M i ≤ pm lo hi a m M (i + 1) := by
    have : (0:ℝ) ≤ (pm lo hi a m M (i + 1) : ℤ) - (pm lo hi a m M i : ℤ) := by rw [abs_le] at w; linarith [w.1]
    exact_mod_cast sub_nonneg.1 this
  have eL : pm lo hi a m M (i + 1) = pm lo hi a m M i + ((pm lo hi a m M (i + 1) - pm lo hi a m M i).toNat : ℤ) := by omega
  have dL : b₀ ∣ (pm lo hi a m M (i + 1) - pm lo hi a m M i).toNat := by
    have : (b₀ : ℤ) ∣ ((pm lo hi a m M (i + 1) - pm lo hi a m M i).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; have := dvd_sub (d (i + 1)) (d i); rwa [sub_sub_sub_cancel_right] at this
    exact Int.natCast_dvd_natCast.1 this
  have T := tile_width o false (pm lo hi a m M i) _ (d i) dL (m : ℝ) κ (by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; exact w) n (k % 2 ^ n) (Nat.mod_lt _ h0)
  rw [← eL] at T
  have : κ / 2 ^ n ≤ 1 := by rw [div_le_one hr]; exact big.1
  exact T.le.trans (by linarith)
theorem mul_div2 (i n : ℕ) : i * 2 ^ n / 2 ^ n = i ∧ i * 2 ^ n % 2 ^ n = 0 := ⟨Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left _ _⟩
theorem GG_x (d : Fin 2) (i : ℕ) : (𝔾).X d (i * (𝔾).R) = if d = 0 then pm Q.x1 (Q.x1 + Q.L1) a1 m M i else pm Q.x2 (Q.x2 + Q.L2) a2 m M i := by
  show (if d = 0 then _ else _) = _
  have : (𝔾).R = 2 ^ n := rfl
  rw [this, (mul_div2 i n).1, (mul_div2 i n).2, xp0, xp0]
theorem GG_t (i : ℕ) : (𝔾).T (i * (𝔾).R) = pm Q.t0 Q.t1 at' m M i := by
  show pm Q.t0 Q.t1 at' (m:ℝ) M (i * 2 ^ n / 2 ^ n) + (pm Q.t0 Q.t1 at' m M (i * 2 ^ n / 2 ^ n + 1) - pm Q.t0 Q.t1 at' m M (i * 2 ^ n / 2 ^ n)) * ((i * 2 ^ n % 2 ^ n : ℕ) : ℝ) / 2 ^ n = _
  rw [(mul_div2 i n).1, (mul_div2 i n).2]; simp
/-- **all elementary widths** -/
theorem GG_w (h : Sh Q o a1 a2 at' m M n κ) (k : Fin 3) {b : ℕ} (hb : b < (𝔾).N) : |((𝔾).P k (b + 1) - (𝔾).P k b) - m / 2 ^ n| ≤ 257 := by
  have hb : b < M * 2 ^ n := hb
  have e1 : ((Q.x1 + Q.L1 : ℤ) : ℝ) = (Q.x1 : ℝ) + Q.L1 := by push_cast; rfl
  have e2 : ((Q.x2 + Q.L2 : ℤ) : ℝ) = (Q.x2 : ℝ) + Q.L2 := by push_cast; rfl
  have d1 : (b₀ : ℤ) ∣ Q.x1 + Q.L1 - o.1 := by rw [show Q.x1 + Q.L1 - o.1 = (Q.x1 - o.1) + Q.L1 by ring]; exact dvd_add h.o1 (Int.natCast_dvd_natCast.2 h.o3)
  have d2 : (b₀ : ℤ) ∣ Q.x2 + Q.L2 - o.2 := by rw [show Q.x2 + Q.L2 - o.2 = (Q.x2 - o.2) + Q.L2 by ring]; exact dvd_add h.o2 (Int.natCast_dvd_natCast.2 h.o4)
  fin_cases k
  · have := oneX h.M2 h.κ0 h.bm h.o1 d1 h.c1 (by rw [e1]; exact h.x1) h.big hb
    rw [Int.cast_sub] at this; exact this
  · have := oneX h.M2 h.κ0 h.bm h.o2 d2 h.c2 (by rw [e2]; exact h.x2) h.big hb
    rw [Int.cast_sub] at this; exact this
  · show |((𝔾).T (b + 1) - (𝔾).T b) - m / 2 ^ n| ≤ 257
    have h0 : 0 < 2 ^ n := by positivity
    have hr : (0:ℝ) < 2 ^ n := by positivity
    have w := pm_w h.M2 h.κ0 h.tt.1 h.tt.2 (b / 2 ^ n) ((Nat.div_lt_iff_lt_mul h0).2 hb)
    have e : (𝔾).T (b + 1) - (𝔾).T b = (pm Q.t0 Q.t1 at' m M (b / 2 ^ n + 1) - pm Q.t0 Q.t1 at' m M (b / 2 ^ n)) / 2 ^ n := by
      show (pm Q.t0 Q.t1 at' m M ((b + 1) / 2 ^ n) + _) - _ = _
      rw [tsucc (pm Q.t0 Q.t1 at' m M) n b]; show _ - (pm Q.t0 Q.t1 at' m M (b / 2 ^ n) + _) = _
      push_cast; field_simp; ring
    rw [e, ← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    have : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith [h.big.1]
theorem GG_ok (h : Sh Q o a1 a2 at' m M n κ) : (𝔾).Ok Q (m / 2 ^ n - 257) := by
  have M2 := h.M2
  have f0 : ∀ {A : Type} [Ring A] (lo hi a m : A), pm lo hi a m M 0 = lo := fun lo hi a m => if_pos rfl
  have f1 : ∀ {A : Type} [Ring A] (lo hi a m : A), pm lo hi a m M M = hi := fun lo hi a m => by unfold pm; rw [if_neg (by omega), if_neg (by omega)]
  have x0 := fun d => GG_x (Q := Q) (o := o) (a1 := a1) (a2 := a2) (at' := at') (m := m) (M := M) (n := n) d 0
  have x1 := fun d => GG_x (Q := Q) (o := o) (a1 := a1) (a2 := a2) (at' := at') (m := m) (M := M) (n := n) d M
  have t0 := GG_t (Q := Q) (o := o) (a1 := a1) (a2 := a2) (at' := at') (m := m) (M := M) (n := n) 0
  have t1 := GG_t (Q := Q) (o := o) (a1 := a1) (a2 := a2) (at' := at') (m := m) (M := M) (n := n) M
  simp only [zero_mul, f0, f1] at x0 x1 t0 t1
  exact ⟨by show 0 < M; omega, by show 0 < 2 ^ n; positivity, by linarith [h.big.2], fun k => ⟨by linarith [h.big.2], fun b hb => by have := GG_w h k hb; rw [abs_le] at this; linarith [this.1]⟩,
    (x0 0).trans (if_pos rfl), (x1 0).trans (if_pos rfl), (x0 1).trans (if_neg (by decide)), (x1 1).trans (if_neg (by decide)), t0, t1⟩
/-! ### cubes of inner cells -/
/-- exact halving of a multiple of the grain -/
theorem xexact (o : ℤ) (lo : ℤ) (w : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ w) (e : ℕ) : ∀ j ≤ e, ∀ i ≤ 2 ^ j, xplane o false lo (lo + ((2 ^ e * w : ℕ) : ℤ)) j i = lo + ((i * 2 ^ (e - j) * w : ℕ) : ℤ)
  | 0, _, i, hi => by
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp [xplane]
  | j + 1, hj, i, hi => by
    have ih := xexact o lo w h1 h2 e j (by omega)
    have p2 : 2 ^ (e - j) = 2 * 2 ^ (e - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [pow_succ] at hi
    rw [xplane]
    split_ifs with h
    · rw [ih _ (by omega), p2]; congr 2
      have : i = i / 2 * 2 := by omega
      conv_rhs => rw [this]
      ring
    · rw [ih _ (by omega), ih _ (by omega)]
      set q := i / 2 with hq
      have e1 : i = 2 * q + 1 := by omega
      obtain ⟨α, hα⟩ := h1; obtain ⟨β, hβ⟩ := h2
      have e2 : (((lo + ((q * 2 ^ (e - j) * w : ℕ) : ℤ) + (lo + (((q + 1) * 2 ^ (e - j) * w : ℕ) : ℤ)) : ℤ) : ℚ) / 2) = ((lo + ((i * 2 ^ (e - (j + 1)) * w : ℕ) : ℤ) : ℤ) : ℚ) := by
        rw [p2, e1]; push_cast; ring
      rw [e2]; unfold roundTo; simp only [Bool.false_eq_true, if_false]
      have e3 : ((lo + ((i * 2 ^ (e - (j + 1)) * w : ℕ) : ℤ) : ℤ) : ℤ) = o + b₀ * (α + ((i * 2 ^ (e - (j + 1)) * β : ℕ) : ℤ)) := by
        rw [hβ]; push_cast; linear_combination hα
      rw [e3]
      have b0 : (b₀ : ℚ) ≠ 0 := by norm_num [b₀]
      have e4 : (((o + b₀ * (α + ((i * 2 ^ (e - (j + 1)) * β : ℕ) : ℤ)) : ℤ) : ℚ) - o) / b₀ = ((α + ((i * 2 ^ (e - (j + 1)) * β : ℕ) : ℤ) : ℤ) : ℚ) := by push_cast; field_simp; ring
      rw [e4, Int.floor_intCast]
/-- **the elementary planes of a cube of `2^e` inner cells are its own dyadic planes** -/
theorem own_x {o lo hi a : ℤ} {m M n l e : ℕ} (b3 : (b₀ : ℤ) ∣ a - o) (bm : b₀ ∣ m) (hl : 1 ≤ l) (hu : l + 2 ^ e < M) {k : ℕ} (hk : k ≤ 2 ^ (e + n)) :
    xplane o false (pm lo hi a m M ((l * 2 ^ n + k) / 2 ^ n)) (pm lo hi a m M ((l * 2 ^ n + k) / 2 ^ n + 1)) n ((l * 2 ^ n + k) % 2 ^ n) = xplane o false (pm lo hi a m M l) (pm lo hi a m M l + ((2 ^ e * m : ℕ) : ℤ)) (e + n) k := by
  have h0 : 0 < 2 ^ n := by positivity
  have pl : ∀ i, 1 ≤ i → i < M → pm lo hi a m M i = a + ((i - 1 : ℕ) : ℤ) * m := fun i h1 h2 => by unfold pm; rw [if_neg (by omega), if_pos h2]
  have d1 : (b₀ : ℤ) ∣ pm lo hi a m M l - o := by
    rw [pl l hl (by have := Nat.one_le_two_pow (n := e); omega), show a + ((l - 1 : ℕ) : ℤ) * m - o = (a - o) + ((l - 1 : ℕ) : ℤ) * m by ring]
    exact dvd_add b3 (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 bm) _)
  have X := xexact o (pm lo hi a m M l) m d1 bm e e le_rfl
  have q1 : (l * 2 ^ n + k) / 2 ^ n = l + k / 2 ^ n := by rw [Nat.mul_comm, Nat.mul_add_div h0]
  have q2 : (l * 2 ^ n + k) % 2 ^ n = k % 2 ^ n := by rw [Nat.mul_comm, Nat.mul_add_mod]
  rw [q1, q2]
  have shf : ∀ i, l + i < M → pm lo hi a m M (l + i) = pm lo hi a m M l + ((i * m : ℕ) : ℤ) := fun i h => by
    rw [pl _ (by omega) h, pl _ hl (by omega), show l + i - 1 = (l - 1) + i by omega]; push_cast; ring
  by_cases hlt : k = 2 ^ (e + n)
  · have : k / 2 ^ n = 2 ^ e := by rw [hlt, pow_add, Nat.mul_div_cancel _ h0]
    have h3 : k % 2 ^ n = 0 := by rw [hlt, pow_add, Nat.mul_mod_left]
    rw [this, h3, xp0, hlt, xp1, shf _ hu]
  · have hi1 : k / 2 ^ n < 2 ^ e := by rw [Nat.div_lt_iff_lt_mul h0, ← pow_add]; omega
    have R := xplane_restrict o false (pm lo hi a m M l) (pm lo hi a m M l + ((2 ^ e * m : ℕ) : ℤ)) e (k / 2 ^ n) n (k % 2 ^ n) (Nat.mod_lt _ h0).le
    rw [X _ hi1.le, X _ hi1, Nat.sub_self, pow_zero, mul_one, mul_one, Nat.div_add_mod] at R
    rw [← R, shf _ (by omega), show l + k / 2 ^ n + 1 = l + (k / 2 ^ n + 1) by ring, shf _ (by omega)]
theorem own_t {lo hi a : ℝ} {m M n l e : ℕ} (hl : 1 ≤ l) (hu : l + 2 ^ e < M) {k : ℕ} (hk : k ≤ 2 ^ (e + n)) :
    pm lo hi a (m : ℝ) M ((l * 2 ^ n + k) / 2 ^ n) + (pm lo hi a m M ((l * 2 ^ n + k) / 2 ^ n + 1) - pm lo hi a m M ((l * 2 ^ n + k) / 2 ^ n)) * (((l * 2 ^ n + k) % 2 ^ n : ℕ) : ℝ) / 2 ^ n =
      pm lo hi a m M l + (2 ^ e * m : ℝ) * k / 2 ^ (e + n) := by
  have h0 : 0 < 2 ^ n := by positivity
  have pl : ∀ i, 1 ≤ i → i < M → pm lo hi a (m : ℝ) M i = a + ((i - 1 : ℕ) : ℝ) * m := fun i h1 h2 => by unfold pm; rw [if_neg (by omega), if_pos h2]
  have q1 : (l * 2 ^ n + k) / 2 ^ n = l + k / 2 ^ n := by rw [Nat.mul_comm, Nat.mul_add_div h0]
  have q2 : (l * 2 ^ n + k) % 2 ^ n = k % 2 ^ n := by rw [Nat.mul_comm, Nat.mul_add_mod]
  have shf : ∀ i, l + i < M → pm lo hi a (m : ℝ) M (l + i) = pm lo hi a m M l + i * m := fun i h => by
    rw [pl _ (by omega) h, pl _ hl (by omega), show l + i - 1 = (l - 1) + i by omega]; push_cast; ring
  have ek : (k : ℝ) = 2 ^ n * (k / 2 ^ n : ℕ) + (k % 2 ^ n : ℕ) := by exact_mod_cast (Nat.div_add_mod k (2 ^ n)).symm
  have hr : (2:ℝ) ^ n ≠ 0 := by positivity
  have he : (2:ℝ) ^ e ≠ 0 := by positivity
  rw [q1, q2]
  by_cases hlt : k = 2 ^ (e + n)
  · have h2 : k / 2 ^ n = 2 ^ e := by rw [hlt, pow_add, Nat.mul_div_cancel _ h0]
    have h3 : k % 2 ^ n = 0 := by rw [hlt, pow_add, Nat.mul_mod_left]
    rw [h2, h3, shf _ hu, hlt]; push_cast; field_simp; ring
  · have hi1 : k / 2 ^ n < 2 ^ e := by rw [Nat.div_lt_iff_lt_mul h0, ← pow_add]; omega
    rw [shf _ (by omega), show l + k / 2 ^ n + 1 = l + (k / 2 ^ n + 1) by ring, shf _ (by omega), pow_add]
    rw [ek]; push_cast; field_simp; ring
theorem last_e {B m : ℕ} (hB : 0 < B) (hm : B ≤ m) (e : ℕ) : lastLevel B (2 ^ e * m) = e + lastLevel B m := by
  have hm' : (B:ℝ) ≤ m := by exact_mod_cast hm
  have b0 : (0:ℝ) < B := by exact_mod_cast hB
  induction e with
  | zero => simp
  | succ e ih =>
    have : (1:ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    rw [last_half hB (by rw [pow_succ]; nlinarith), show (2:ℝ) ^ (e + 1) * m / 2 = 2 ^ e * m by rw [pow_succ]; ring, ih]; ring
end
end FH.QF
#print axioms FH.QF.GG_ok
#print axioms FH.QF.own_x
#print axioms FH.QF.own_t
