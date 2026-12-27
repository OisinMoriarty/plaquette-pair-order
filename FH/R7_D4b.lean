/-
FH.R7_D4b: Theorem D.4 (l. 3139), continued: the event lists for an admitted record. Regular sides: `|m|` pins, all in the first gap; the letter count stays in the middle by `count_ok`. Screened sides: letters are produced by pins (Lemma B.12),
no condition on the count. No axioms, no `sorry`.
-/
import FH.R7_D4
open scoped ENNReal
noncomputable section
namespace FH.R7
open FH FH.Fin
variable {R : Finset Site} {D : ℕ}

/-- sizes of the lists: interior, first and last -/
def KK (D : ℕ) : ℕ := 100 * D + 20
def FF (M D : ℕ) : ℕ := M * (144 * D + 27) + 140 * D + 30
theorem KF {M : ℕ} : KK D ≤ FF M D := by unfold KK FF; omega
theorem Sz.mono {p f K F p' f' K' F' : ℕ} (h1 : p ≤ p') (h2 : f ≤ f') (h3 : K ≤ K') (h4 : F ≤ F') {L : List FreeEvent} : ∀ {r : List (Timed × List FreeEvent)}, Sz p f K F L r → Sz p' f' K' F' L r
  | [], h => le_trans h h2
  | _ :: _, h => ⟨h.1.trans h1, Szt.mono h3 h4 h.2⟩
/-- what is to be shown for a wall `w, w'` and actions `as` with at most `np` pins -/
def Goal (R : Finset Site) (D : ℕ) (w w' : Word) (as : List (ℝ × Unit1)) (np : ℕ) : Prop := ∃ W : Word, (∀ x ∈ R, W x = w' x) ∧
  ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some W ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ np ∧ Sz (FF R.card D) (FF R.card D) (KK D) (FF R.card D) L r
/-- the final word with the outside of `w` -/
def pat (R : Finset Site) (w w' : Word) : Word := fun x => if x ∈ R then w' x else w x
theorem pat_in {w w' : Word} {x : Site} (h : x ∈ R) : pat R w w' x = w' x := if_pos h
theorem count_pat {w w' : Word} : count R (pat R w w') = count R w' := Finset.sum_congr rfl fun x hx => by rw [pat_in hx]
theorem parity_pat {w w' : Word} : parity R (pat R w w') = parity R w' := Finset.sum_congr rfl fun x hx => by rw [pat_in hx]
theorem mob_pat {w w' : Word} (h : Mobile R w') : Mobile R (pat R w w') := by
  rcases h with ⟨x, hx, h⟩ | ⟨x, hx, y, hy, a, h, e⟩
  · exact Or.inl ⟨x, hx, by rw [pat_in hx]; exact h⟩
  · exact Or.inr ⟨x, hx, y, hy, a, by rw [pat_in hx]; exact h, by rw [pat_in hx, pat_in hy]; exact e⟩

theorem prodle {M a b m c : ℕ} (h : m ≤ M) (e : a + c ≤ b) : M * a + m * c ≤ M * b :=
  calc _ ≤ M * a + M * c := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    _ = M * (a + c) := (Nat.mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ e
/-- **regular sides** -/
theorem goalN (h : Rect R D) {w w' : Word} (as : List (ℝ × Unit1)) (hx : ∀ q ∈ as, q.2.x ∈ R) {ν Δ : ℝ} (hν : |ν - 1| ≤ 1 / 4) (hD : 40 * Δ + 32 ≤ R.card)
    (h1 : |(count R w : ℝ) - ν * R.card| ≤ Δ) (h2 : |(count R w' : ℝ) - ν * R.card| ≤ Δ) (m1 : Mobile R w) (m2 : Mobile R w') (hs : ∀ i < as.length, |(sn (as.take i) : ℝ)| ≤ 8 * Δ + 2) (hs' : |(sn as : ℝ)| ≤ 8 * Δ + 2)
    (hp : parity R w + sp as = parity R w') : Goal R D w w' as (count R w' - count R w - sn as).natAbs := by
  set M := R.card with hM
  set m := count R w' - count R w - sn as with hm
  have D0 : 0 ≤ Δ := (abs_nonneg _).trans h1
  have M0 : (32 : ℝ) ≤ M := by linarith
  have M6 : 6 ≤ M := by have : (6 : ℝ) ≤ M := by linarith
                        exact_mod_cast this
  have mR : |(m : ℝ)| ≤ 10 * Δ + 2 := by
    rw [hm]; push_cast; rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hs'.1, hs'.2]
  have mM : m.natAbs ≤ M := by
    have : ((m.natAbs : ℕ) : ℝ) ≤ M := by rw [Nat.cast_natAbs, Int.cast_abs]; linarith
    exact_mod_cast this
  -- a count near `νM` is in the middle
  have mid : ∀ z : ℤ, |(z : ℝ) - ν * M| ≤ 19 * Δ + 4 → 2 < z ∧ z + 2 < 2 * M := fun z hz => by
    rw [abs_le] at hz hν
    have a1 : 3 / 4 * (M : ℝ) ≤ ν * M := mul_le_mul_of_nonneg_right (by linarith [hν.1]) (by linarith)
    have a2 : ν * M ≤ 5 / 4 * (M : ℝ) := mul_le_mul_of_nonneg_right (by linarith [hν.2]) (by linarith)
    constructor
    · have : ((2 : ℤ) : ℝ) < z := by push_cast; linarith [hz.1]
      exact_mod_cast this
    · have : ((z + 2 : ℤ) : ℝ) < ((2 * M : ℤ) : ℝ) := by push_cast; linarith [hz.2]
      exact_mod_cast this
  obtain ⟨w1, r1, bl⟩ := mob m1
  obtain ⟨A0, r2, k0⟩ := clean h M w1 ns_le bl
  have c0 : count R A0 = count R w := by rw [r2.inv.1, r1.inv.1]
  obtain ⟨A, r3, kA, cA, pA⟩ := addP h M6 (decide (0 ≤ m)) m.natAbs A0 k0 fun i hi => by
    refine mid _ ?_
    have hi' : (i : ℝ) ≤ |(m : ℝ)| := by
      have : (i : ℝ) ≤ (m.natAbs : ℕ) := by exact_mod_cast hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    replace hi' := hi'.trans mR
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [c0]; rw [abs_le] at *
    split <;> push_cast <;> constructor <;> linarith [h1.1, h1.2]
  have cA' : count R A = count R w + m := by
    rw [cA, c0]; congr 1
    by_cases k : 0 ≤ m
    · simp only [k, decide_true, if_true]; omega
    · simp only [k, decide_false, Bool.false_eq_true, if_false]; omega
  obtain ⟨w2, s1, bl2⟩ := mob (mob_pat (w := w) m2)
  obtain ⟨B, s2, kB⟩ := clean h M w2 ns_le bl2
  have cB : count R B = count R w' := by rw [s2.inv.1, s1.inv.1, count_pat]
  have pB : parity R B = parity R w' := by rw [s2.inv.2, s1.inv.2, parity_pat]
  have pA' : parity R A = parity R w := by rw [pA, r2.inv.2, r1.inv.2]
  have ab := (r1.trans r2).trans r3
  have bb := (s1.trans s2).symm
  have P := progN h M6 kB as A kA hx (fun i hi => by
      have := mid (count R A + sn (as.take i)) (by
        have := hs i hi
        rw [cA']; push_cast; rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, this.1, this.2, mR.1, mR.2])
      exact this) (by rw [cA', cB, hm]; ring) (by rw [pA', pB, hp]) (fun x hx' => by
      rw [ab.out hx', ← bb.out hx']; exact (if_neg hx').symm)
  obtain ⟨L, r, e1, e2, e3, e4, e5⟩ := frame ab bb P
  refine ⟨_, fun x hx => pat_in hx, L, r, e1, e2, e3, by simpa using e4, e5.mono ?_ ?_ ?_ ?_⟩
  all_goals simp only [FF, KK, ← hM]
  · have := prodle (a := 12 * D + 3) (b := 144 * D + 27) (c := 5 * (12 * D + 3) + (40 * D + 2)) mM (by omega); omega
  · have := prodle (a := (12 * D + 3) + 20 * D + (12 * D + 3)) (b := 144 * D + 27) (c := 5 * (12 * D + 3) + (40 * D + 2)) mM (by omega)
    rw [Nat.mul_add, Nat.mul_add] at this; omega
  · omega
  · have := Nat.mul_le_mul_left M (show (20 * D) + (12 * D + 3) ≤ 144 * D + 27 by omega)
    rw [Nat.mul_add] at this; omega
/-- **screened sides** -/
theorem goalP (h : Rect R D) (hM : 6 ≤ R.card) {w w' : Word} (as : List (ℝ × Unit1)) (hx : ∀ q ∈ as, q.2.x ∈ R) (hp : parity R w + sp as = parity R w') : Goal R D w w' as (4 * as.length + 4 * R.card + 2) := by
  set M := R.card with hM'
  obtain ⟨w1, r1, bl⟩ := mobP h (by omega) w
  obtain ⟨A, r2, kA⟩ := clean h M w1 ns_le bl
  obtain ⟨w2, s1, bl2⟩ := mobP h (by omega) (pat R w w')
  obtain ⟨B, s2, kB⟩ := clean h M w2 ns_le bl2
  have ab := r1.trans r2
  have bb := (s1.trans s2).symm
  have P := progP h hM kB as A kA hx (by rw [ab.par, ← bb.par, parity_pat, hp]) (fun x hx' => by
      rw [ab.out hx', ← bb.out hx']; exact (if_neg hx').symm)
  obtain ⟨L, r, e1, e2, e3, e4, e5⟩ := frame ab bb P
  refine ⟨_, fun x hx => pat_in hx, L, r, e1, e2, e3, by omega, e5.mono ?_ ?_ ?_ ?_⟩
  all_goals simp only [FF, KK, ← hM']
  · have := Nat.mul_le_mul_left M (show (12 * D + 3) ≤ 144 * D + 27 by omega); omega
  · have := Nat.mul_le_mul_left M (show (12 * D + 3) + 20 * D + 4 + (12 * D + 3) ≤ 144 * D + 27 by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at this; omega
  · omega
  · have := Nat.mul_le_mul_left M (show (20 * D) + 4 + (12 * D + 3) ≤ 144 * D + 27 by omega)
    rw [Nat.mul_add, Nat.mul_add] at this; omega
end FH.R7
