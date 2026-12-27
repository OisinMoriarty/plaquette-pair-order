/-
FH.K_PlA: combinatorics for the placement of pins (l. 3490): equal four-way splits by the digits of the index, counts in residue classes, dyadic planes, slot times by the pigeonhole principle. No axioms, no `sorry`.
-/
import FH.D_CiteLib
open Filter Topology
noncomputable section
namespace FH.K
open FH

/-! ## Equal four-way splits: base-4 digits, lowest digit first -/
def dX : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => 2 * dX k r + r / 4 ^ k % 2
def dY : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => 2 * dY k r + r / 4 ^ k / 2 % 2
theorem dX_lt : ∀ k r, dX k r < 2 ^ k
  | 0, r => by simp [dX]
  | k + 1, r => by have := dX_lt k r; have := Nat.mod_lt (r / 4 ^ k) two_pos; rw [dX, pow_succ]; omega
theorem dY_lt : ∀ k r, dY k r < 2 ^ k
  | 0, r => by simp [dY]
  | k + 1, r => by have := dY_lt k r; have := Nat.mod_lt (r / 4 ^ k / 2) two_pos; rw [dY, pow_succ]; omega
theorem dX_anc (i : ℕ) : ∀ e r, dX (i + e) r / 2 ^ e = dX i r
  | 0, r => by simp
  | e + 1, r => by
    rw [← dX_anc i e r, pow_succ', ← Nat.div_div_eq_div_mul, ← add_assoc, dX]; congr 1; omega
theorem dY_anc (i : ℕ) : ∀ e r, dY (i + e) r / 2 ^ e = dY i r
  | 0, r => by simp
  | e + 1, r => by
    rw [← dY_anc i e r, pow_succ', ← Nat.div_div_eq_div_mul, ← add_assoc, dY]; congr 1; omega
theorem code : ∀ i a b, a < 2 ^ i → b < 2 ^ i → ∃ c < 4 ^ i, ∀ r, (dX i r = a ∧ dY i r = b) ↔ r % 4 ^ i = c
  | 0, a, b, ha, hb => ⟨0, by simp, fun r => by simp only [pow_zero] at *; simp [dX, dY, Nat.mod_one]; omega⟩
  | i + 1, a, b, ha, hb => by
    rw [pow_succ] at ha hb
    obtain ⟨c, hc, h⟩ := code i (a / 2) (b / 2) (by omega) (by omega)
    have p : 0 < 4 ^ i := by positivity
    refine ⟨c + 4 ^ i * (a % 2 + 2 * (b % 2)), ?_, fun r => ?_⟩
    · rw [pow_succ]
      have : a % 2 + 2 * (b % 2) ≤ 3 := by omega
      nlinarith
    · rw [Nat.mod_pow_succ, dX, dY]
      have m1 : r % 4 ^ i < 4 ^ i := Nat.mod_lt _ p
      have e : (dX i r = a / 2 ∧ dY i r = b / 2) ∧ r / 4 ^ i % 4 = a % 2 + 2 * (b % 2) ↔ r % 4 ^ i + 4 ^ i * (r / 4 ^ i % 4) = c + 4 ^ i * (a % 2 + 2 * (b % 2)) := by
        rw [h r]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1, h2]
        · intro h'
          have h1 := congrArg (· % 4 ^ i) h'
          simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_eq_of_lt hc] at h1
          rw [h1] at h'
          exact ⟨h1, Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel h')⟩
      rw [← e]
      omega
theorem dig_inj {i r r' : ℕ} (h : r < 4 ^ i) (h' : r' < 4 ^ i) (e : dX i r = dX i r') (e' : dY i r = dY i r') : r = r' := by
  obtain ⟨c, -, hc⟩ := code i _ _ (dX_lt i r) (dY_lt i r)
  have a := (hc r).1 ⟨rfl, rfl⟩; have b := (hc r').1 ⟨e.symm, e'.symm⟩
  rw [Nat.mod_eq_of_lt h] at a; rw [Nat.mod_eq_of_lt h'] at b; omega
theorem cnt_mod {m c : ℕ} (hc : c < m) : ∀ n, ((Finset.range n).filter fun r => r % m = c).card = (n + (m - 1 - c)) / m
  | 0 => by rw [Nat.div_eq_of_lt (by omega)]; simp
  | n + 1 => by
    have m0 : 0 < m := by omega
    rw [Finset.range_add_one, Finset.filter_insert, show n + 1 + (m - 1 - c) = n + (m - 1 - c) + 1 by ring, Nat.succ_div, ← cnt_mod hc n]
    have e : m ∣ n + (m - 1 - c) + 1 ↔ n % m = c := by
      have := Nat.div_add_mod n m; have := Nat.mod_lt n m0
      constructor
      · rintro ⟨k, hk⟩
        have h1 : (n + (m - c)) % m = 0 := by rw [show n + (m - c) = m * k by omega]; exact Nat.mul_mod_right _ _
        have h2 : (n % m + (m - c)) % m = 0 := by rw [Nat.mod_add_mod]; exact h1
        obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h2
        rcases j with _ | _ | j
        · omega
        · omega
        · have : m * (j + 1 + 1) = m * j + m + m := by ring
          omega
      · intro h; exact ⟨n / m + 1, by rw [mul_add]; omega⟩
    by_cases h : n % m = c
    · rw [if_pos h, if_pos (e.2 h), Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg fun h' => h (e.1 h'), add_zero]
/-- every node of the quaternary tree gets the equal share up to 1 -/
theorem share (i a b n : ℕ) (ha : a < 2 ^ i) (hb : b < 2 ^ i) : |(((Finset.range n).filter fun r => dX i r = a ∧ dY i r = b).card : ℝ) - n / 4 ^ i| ≤ 1 := by
  obtain ⟨c, hc, h⟩ := code i a b ha hb
  simp only [h]
  rw [cnt_mod hc]
  set m := 4 ^ i with hm
  have m0 : 0 < m := by omega
  have e : (4 : ℝ) ^ i = m := by rw [hm]; push_cast; rfl
  rw [e]
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  set q := (n + (m - 1 - c)) / m with hq
  have a1 : m * q ≤ n + (m - 1 - c) := Nat.mul_div_le _ _
  have a2 : n + (m - 1 - c) < m * (q + 1) := Nat.lt_mul_div_succ _ m0
  have a1 : m * q ≤ n + m := by omega
  have a2 : n < m * (q + 1) := by omega
  have a1 : (m : ℝ) * q ≤ n + m := by exact_mod_cast a1
  have a2 : (n : ℝ) ≤ m * (q + 1) := by exact_mod_cast a2.le
  rw [abs_le]
  constructor
  · have : (n : ℝ) / m ≤ q + 1 := by rw [div_le_iff₀ m0']; linarith
    linarith
  · have : (q : ℝ) - 1 ≤ n / m := by rw [le_div_iff₀ m0']; linarith
    linarith

/-! ## Planes -/
theorem node {p : ℕ → ℝ} {n : ℕ} (mono : ∀ i j, i ≤ j → j ≤ n → p i ≤ p j) {k a m : ℕ} (hm : 0 < m) (hk : k < n) (ha : (a + 1) * m ≤ n) {v : ℝ} (hv : v ∈ Set.Ico (p k) (p (k + 1))) :
    v ∈ Set.Ico (p (a * m)) (p ((a + 1) * m)) ↔ k / m = a := by
  have e : k / m = a ↔ a * m ≤ k ∧ k < (a + 1) * m := by
    constructor
    · rintro rfl; exact ⟨Nat.div_mul_le_self _ _, by rw [add_mul, one_mul, mul_comm]; have := Nat.div_add_mod k m; have := Nat.mod_lt k hm; omega⟩
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h; push_neg at h
      have := mono (k + 1) (a * m) h ((Nat.mul_le_mul_right m (Nat.le_succ a)).trans ha); linarith [hv.2]
    · by_contra h; push_neg at h
      have := mono _ _ h hk.le; linarith [hv.1]
  · rintro ⟨h1, h2⟩
    exact ⟨(mono _ _ h1 hk.le).trans hv.1, hv.2.trans_le (mono _ _ h2 ha)⟩
theorem cover {p : ℕ → ℝ} {v : ℝ} : ∀ n, p 0 ≤ v → v < p n → ∃ k < n, v ∈ Set.Ico (p k) (p (k + 1))
  | 0, h, h' => absurd h' (not_lt.2 h)
  | n + 1, h, h' => by
    by_cases c : v < p n
    · obtain ⟨k, hk, a⟩ := cover n h c; exact ⟨k, by omega, a⟩
    · exact ⟨n, by omega, not_lt.1 c, h'⟩
section
variable {o lo hi : ℤ} {up : Bool}
theorem xp_lvl (j e k : ℕ) : xplane o up lo hi (j + e) (k * 2 ^ e) = xplane o up lo hi j k := by
  induction e with
  | zero => simp
  | succ e ih => rw [← ih, ← add_assoc, pow_succ, show k * (2 ^ e * 2) = 2 * (k * 2 ^ e) by ring, xplane_even_D]
/-- repeated halving with rounding keeps a spacing on the lattice -/
theorem xp_gap (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : (b₀ : ℤ) ∣ hi - o) {g : ℤ} (hg : (b₀ : ℤ) ∣ g) : ∀ (j : ℕ), g * 2 ^ j ≤ hi - lo →
    ∀ k, (k ≤ 2 ^ j → (b₀ : ℤ) ∣ xplane o up lo hi j k - o) ∧ (k < 2 ^ j → g ≤ xplane o up lo hi j (k + 1) - xplane o up lo hi j k) := by
  intro j
  induction j generalizing g with
  | zero =>
    intro hh k
    constructor
    · intro hk
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl <;> simp [xplane, h1, h2]
    · intro hk
      have : k = 0 := by simpa using hk
      subst this; simpa [xplane] using hh
  | succ j ih =>
    intro hh k
    have IH := ih (g := g * 2) (Dvd.dvd.mul_right hg 2) (by rw [pow_succ] at hh; linarith)
    have odd : ∀ l, l < 2 ^ j → (b₀ : ℤ) ∣ xplane o up lo hi (j + 1) (2 * l + 1) - o ∧ xplane o up lo hi j l + g ≤ xplane o up lo hi (j + 1) (2 * l + 1) ∧ xplane o up lo hi (j + 1) (2 * l + 1) ≤ xplane o up lo hi j (l + 1) - g := by
      intro l hl
      have a := (IH l).1 hl.le; have b := (IH (l + 1)).1 hl
      have c := (IH l).2 hl
      rw [xplane_odd_D]
      set A := xplane o up lo hi j l; set B := xplane o up lo hi j (l + 1)
      have r := roundTo_between_D (o := o) (up := up) (lo := A + g) (hi := B - g) (m := ((A + B : ℤ) : ℚ) / 2) (by rw [show A + g - o = (A - o) + g by ring]; exact dvd_add a hg) (by rw [show B - g - o = (B - o) - g by ring]; exact dvd_sub b hg)
        (by rw [le_div_iff₀ (by norm_num)]; have : (A + g) * 2 ≤ A + B := by linarith
            exact_mod_cast this)
        (by rw [div_le_iff₀ (by norm_num)]; have : A + B ≤ (B - g) * 2 := by linarith
            exact_mod_cast this)
      exact ⟨r.2.2, r.1, r.2.1⟩
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [xplane_even_D]
      refine ⟨fun h => (IH l).1 (by rw [pow_succ] at h; omega), fun h => ?_⟩
      have := (odd l (by rw [pow_succ] at h; omega)).2.1; linarith
    · refine ⟨fun h => (odd l (by rw [pow_succ] at h; omega)).1, fun h => ?_⟩
      rw [show 2 * l + 1 + 1 = 2 * (l + 1) by ring, xplane_even_D]
      have := (odd l (by rw [pow_succ] at h; omega)).2.2; linarith
theorem xp_ends (j : ℕ) : xplane o up lo hi j 0 = lo ∧ xplane o up lo hi j (2 ^ j) = hi := by
  have a := xp_lvl (o := o) (up := up) (lo := lo) (hi := hi) 0 j 0
  have b := xp_lvl (o := o) (up := up) (lo := lo) (hi := hi) 0 j 1
  simp only [zero_add, zero_mul, one_mul] at a b
  rw [a, b]; simp [xplane]
end

/-! ## Slot times -/
theorem pickT (F : Finset ℝ) {l α : ℝ} (hl : 0 < l) (h : 6 * l * (F.card + 2) < 4) : ∃ s, α < s ∧ s + l < α + 4 ∧ ∀ c ∈ F, 3 * l ≤ |s - c| := by
  classical
  by_contra hn
  push_neg at hn
  have H : ∀ m ∈ Finset.range (F.card + 1), ∃ c ∈ F, |α + 6 * l * (m + 1) - c| < 3 * l := fun m hm => by
    have hm : (m : ℝ) ≤ F.card := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact hn _ (by have : 0 < 6 * l * (m + 1) := by positivity
                   linarith) (by nlinarith)
  choose! f hf hd using H
  obtain ⟨a, ha, b, hb, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hf
  have h1 := abs_lt.1 (hd a ha); have h2 := abs_lt.1 (hd b hb)
  rw [e] at h1
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    nlinarith [h1.1, h2.2]
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    nlinarith [h1.2, h2.1]
theorem slots (F : Finset ℝ) {l : ℝ} (hl : 0 < l) : ∀ (N : ℕ) (α : Fin N → ℝ), 6 * l * (F.card + N + 2) < 4 →
    ∃ s : Fin N → ℝ, (∀ i, α i < s i ∧ s i + l < α i + 4 ∧ ∀ c ∈ F, 3 * l ≤ |s i - c|) ∧ ∀ i j, i ≠ j → 3 * l ≤ |s i - s j|
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | N + 1, α, h => by
    classical
    push_cast at h
    obtain ⟨s, h1, h2⟩ := slots F hl N (fun i => α i.castSucc) (by nlinarith)
    have cd : ((F ∪ Finset.univ.image s).card : ℝ) ≤ F.card + N := by
      have := (Finset.card_union_le F (Finset.univ.image s)).trans (Nat.add_le_add_left (Finset.card_image_le (s := Finset.univ) (f := s)) _)
      rw [Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
    obtain ⟨x, x1, x2, x3⟩ := pickT (F ∪ Finset.univ.image s) (α := α (Fin.last N)) hl (by nlinarith)
    refine ⟨Fin.snoc s x, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact ⟨x1, x2, fun c hc => x3 c (Finset.mem_union_left _ hc)⟩
      · rw [Fin.snoc_castSucc]; exact h1 i
    · have ne : ∀ i, 3 * l ≤ |x - s i| := fun i => x3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      revert hij
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact ne j
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, abs_sub_comm]; exact ne i
      · intro h; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h2 i j fun e => h (by rw [e])
#print axioms share
#print axioms slots
#print axioms xp_gap
end FH.K
