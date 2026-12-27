/-
I1_Grid. For J ∣ m, one sign and one unit cell κ the bins of the cell are split
by the density time before wrapping: inner (0), below the cell (1), above it (2).
On each part the actual times on the circle are ordered as the bins, so the sum of
an increment function over the bins whose time lies in an interval telescopes.
-/
import FH.I6_Rep
import FH.K9_Clamp

open MeasureTheory Filter
set_option linter.unusedVariables false
noncomputable section
namespace FH.I1
open Classical FH.J86M FH.V84S FH.K9

/-- it is enough that G is at most b on the runs of S -/
theorem part_run {M : ℕ} {G : ℝ → ℝ → ℝ} (hG : Increments G) {b : ℝ} (b0 : 0 ≤ b) (x : ℕ → ℝ) (u : Fin M → ℝ) (S : Finset (Fin M))
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → |G (x i) (x (j+1))| ≤ b)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ l, i ≤ l → l ≤ j → l ∈ S) 
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → u i ≤ u j) (I : Set ℝ) (hI : I.OrdConnected) :
    |∑ l, if u l ∈ I then (if l ∈ S then G (x l) (x (l+1)) else 0) else 0| ≤ b := by
  let S' := S.filter fun l => u l ∈ I
  let S1 : Finset ℕ := S'.map Fin.valEmbedding
  have mem (n : ℕ) : n ∈ S1 ↔ ∃ l ∈ S', (l:ℕ) = n := by simp [S1]
  have e : ∑ l, (if u l ∈ I then (if l ∈ S then G (x l) (x (l+1)) else 0) else 0) = ∑ n ∈ S1, G (x n) (x (n+1)) := by
    rw [Finset.sum_map]
    change _ = ∑ l ∈ S.filter fun l => u l ∈ I, G (x l) (x (l+1))
    rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ∈ S)]
    rw [show ∑ l ∈ Finset.univ.filter (fun l => ¬ l ∈ S), (if u l ∈ I then (if l ∈ S then G (x l) (x (l+1)) else 0) else 0) = 0 from
      Finset.sum_eq_zero fun l hl => by rw [if_neg (Finset.mem_filter.1 hl).2]; simp, add_zero]
    refine Finset.sum_congr (by ext l; simp) fun l hl => by rw [if_pos hl]
  rw [e]
  rcases S1.eq_empty_or_nonempty with h0 | hn
  · rw [h0]; simpa using b0
  have hs : ∀ i ∈ S1, ∀ j ∈ S1, ∀ l, i ≤ l → l ≤ j → l ∈ S1 := by
    intro i hi j hj l h1 h2
    obtain ⟨i,hi',rfl⟩ := (mem i).1 hi
    obtain ⟨j,hj',rfl⟩ := (mem j).1 hj
    obtain ⟨i1,i2⟩ := Finset.mem_filter.1 hi'
    obtain ⟨j1,j2⟩ := Finset.mem_filter.1 hj'
    let l' : Fin M := ⟨l, h2.trans_lt j.isLt⟩
    have a1 : i ≤ l' := h1
    have a2 : l' ≤ j := h2
    have m1 := hc i i1 j j1 l' a1 a2
    exact (mem l).2 ⟨l', Finset.mem_filter.2 ⟨m1, hI.out i2 j2 ⟨hu _ i1 _ m1 a1, hu _ m1 _ j1 a2⟩⟩, rfl⟩
  rw [FH.I6.tele hG x S1 hs hn]
  obtain ⟨i,hi,ei⟩ := (mem _).1 (S1.min'_mem hn)
  obtain ⟨j,hj,ej⟩ := (mem _).1 (S1.max'_mem hn)
  have hij : i ≤ j := by
    have : (i:ℕ) ≤ j := by rw [ei, ej]; exact S1.min'_le _ (S1.max'_mem hn)
    exact this
  have := hb i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
  rwa [ei, ej] at this

theorem part_sum {M : ℕ} {G : ℝ → ℝ → ℝ} (hG : Increments G) {b : ℝ} (hb : Bounds G b) (x : ℕ → ℝ) (u : Fin M → ℝ) (S : Finset (Fin M))
    (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ l, i ≤ l → l ≤ j → l ∈ S) (hx : ∀ l ∈ S, 0 ≤ x l ∧ x (l+1) ≤ 1) (hm : Monotone x)
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → u i ≤ u j) (I : Set ℝ) (hI : I.OrdConnected) :
    |∑ l, if u l ∈ I then (if l ∈ S then G (x l) (x (l+1)) else 0) else 0| ≤ b :=
  part_run hG hb.nonneg x u S (fun i hi j hj h => hb _ _ (hx i hi).1 (hm (le_trans (show (i:ℕ) ≤ j from h) (Nat.le_succ _))) (hx j hj).2) hc hu I hI

variable (J m : ℕ)
/-- 0: time in the cell, 1: below, 2: above -/
def side (s : Bool) (κ : ℕ) (l : ℕ) : Fin 3 :=
  if rawk J m 1 s l < κ then 1 else if rawk J m 1 s l < κ + 1 then 0 else 2
/-- the bins of the cell κ in the part z -/
def part (s : Bool) (κ : ℕ) (z : Fin 3) : Finset (Fin (m^2)) :=
  Finset.univ.filter fun l => ucell J m l = κ ∧ side J m s κ l = z
/-- left end of the bin in the time of the cell -/
def loc (κ : ℕ) (l : ℕ) : ℝ := lft J (m^2) l - κ

variable {J m}
theorem raw_mono (s : Bool) {i j : ℕ} (h : i ≤ j) : rawk J m 1 s i ≤ rawk J m 1 s j := by
  unfold rawk lft
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  gcongr

theorem part_conv (s : Bool) (κ : ℕ) (z : Fin 3) : ∀ i ∈ part J m s κ z, ∀ j ∈ part J m s κ z, ∀ l, i ≤ l → l ≤ j → l ∈ part J m s κ z := by
  intro i hi j hj l h1 h2
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at *
  have r1 := raw_mono (J := J) (m := m) s (show (i:ℕ) ≤ l from h1)
  have r2 := raw_mono (J := J) (m := m) s (show (l:ℕ) ≤ j from h2)
  have c1 : ucell J m i ≤ ucell J m l := Nat.div_le_div_right h1
  have c2 : ucell J m l ≤ ucell J m j := Nat.div_le_div_right h2
  refine ⟨by omega, ?_⟩
  have a := hi.2; have b := hj.2
  unfold side at *
  split_ifs at * <;> first | rfl | exact a | exact b | (exfalso; linarith) | (subst a; simp at b)

theorem loc_mono (κ : ℕ) : Monotone (loc J m κ) := fun i j h => by
  unfold loc lft
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  gcongr

theorem part_loc (hJ : 0 < J) (hm : 0 < m) (hd : J ∣ m) (s : Bool) (κ : ℕ) (z : Fin 3) : ∀ l ∈ part J m s κ z, 0 ≤ loc J m κ l ∧ loc J m κ (l+1) ≤ 1 := by
  intro l hl
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨a,b⟩ := K9.bin_cell hJ hm hd l
  rw [hl.1] at a b
  have e : lft J (m^2) (l+1) = lft J (m^2) l + (J:ℝ)/(m^2:ℕ) := by unfold lft; push_cast; ring
  unfold loc
  constructor
  · linarith
  · have : ((l:ℕ) + 1 : ℕ) = (l:ℕ) + 1 := rfl
    rw [e]; linarith

/-- the actual times are ordered on each part -/
theorem part_order (hJ : 0 < J) (hm : 0 < m) (hd : J ∣ m) (s : Bool) {κ : ℕ} (hκ : κ < J) (z : Fin 3) :
    ∀ i ∈ part J m s κ z, ∀ j ∈ part J m s κ z, i ≤ j → V84S.pt J m 1 s i ≤ V84S.pt J m 1 s j := by
  intro i hi j hj h
  have r := raw_mono (J := J) (m := m) s (show (i:ℕ) ≤ j from h)
  have bi := K9.raw_cell hJ hm hd le_rfl s i
  have bj := K9.raw_cell hJ hm hd le_rfl s j
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rw [hi.1] at bi; rw [hj.1] at bj
  have a := hi.2; have b := hj.2
  have j0 : (0:ℝ) < J := by exact_mod_cast hJ
  have m1 : (J:ℝ)/m ≤ 1 := by rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast Nat.le_of_dvd hm hd
  have J1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have k0 : (0:ℝ) ≤ κ := Nat.cast_nonneg _
  have k1 : (κ:ℝ) + 1 ≤ J := by exact_mod_cast hκ
  change FH.V84T.wrap J (rawk J m 1 s i) ≤ FH.V84T.wrap J (rawk J m 1 s j)
  unfold side at a b
  revert r bi bj a b
  generalize rawk J m 1 s i = x
  generalize rawk J m 1 s j = y
  intro r bi bj a b
  -- both times are shifted by the same multiple of J
  have low {w : ℝ} (h1 : (κ:ℝ) - J/m ≤ w) (h2 : w < κ) : FH.V84T.wrap J w = if κ = 0 then w + J else w := by
    split_ifs with h
    · subst h; simp only [Nat.cast_zero] at *; exact wrap_add j0 (by linarith) h2
    · have : (1:ℝ) ≤ κ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      exact FH.V84T.wrap_self (by linarith) (by linarith)
  have high {w : ℝ} (h1 : (κ:ℝ) + 1 ≤ w) (h2 : w < κ + 1 + J/m) : FH.V84T.wrap J w = if κ + 1 = J then w - J else w := by
    split_ifs with h
    · have h' : (κ:ℝ) + 1 = J := by exact_mod_cast h
      exact wrap_sub j0 (by linarith) (by linarith)
    · have : (κ:ℝ) + 1 + 1 ≤ J := by exact_mod_cast (show κ + 1 + 1 ≤ J by omega)
      exact FH.V84T.wrap_self (by linarith) (by linarith)
  by_cases x1 : x < κ
  · rw [if_pos x1] at a
    have y1 : y < κ := by
      by_contra hh
      rw [if_neg hh, ← a] at b
      split_ifs at b <;> simp at b
    rw [low bi.1 x1, low bj.1 y1]
    split_ifs <;> linarith
  · have y1 : ¬ y < κ := fun hh => x1 (r.trans_lt hh)
    rw [if_neg x1] at a
    rw [if_neg y1] at b
    by_cases x2 : x < κ + 1
    · rw [if_pos x2] at a
      have y2 : y < κ + 1 := by
        by_contra hh
        rw [if_neg hh, ← a] at b
        simp at b
      push_neg at x1 y1
      rw [FH.V84T.wrap_self (by linarith) (by linarith), FH.V84T.wrap_self (by linarith) (by linarith)]
      exact r
    · push_neg at x2
      have y2 := x2.trans r
      rw [high x2 bi.2, high y2 bj.2]
      split_ifs <;> linarith

/-- **the probe constant** -/
theorem grid_sum (hJ : 0 < J) (hm : 0 < m) (hd : J ∣ m) (s : Bool) {κ : ℕ} (hκ : κ < J) (z : Fin 3) {G : ℝ → ℝ → ℝ} (hG : Increments G)
    {b : ℝ} (hb : Bounds G b) (I : Set ℝ) (hI : I.OrdConnected) :
    |∑ l : Fin (m^2), if V84S.pt J m 1 s l ∈ I then (if l ∈ part J m s κ z then G (loc J m κ l) (loc J m κ (l+1)) else 0) else 0| ≤ b :=
  part_sum hG hb (loc J m κ) (fun l => V84S.pt J m 1 s l) _ (part_conv s κ z) (part_loc hJ hm hd s κ z) (loc_mono κ)
    (part_order hJ hm hd s hκ z) I hI

/-- on the inner part the actual time is the time in the cell -/
theorem inner_time {s : Bool} {κ : ℕ} (hκ : κ < J) {l : Fin (m^2)} (hl : l ∈ part J m s κ 0) :
    (κ:ℝ) ≤ V84S.pt J m 1 s l ∧ V84S.pt J m 1 s l ≤ κ + 1 := by
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have a := hl.2
  have k1 : (κ:ℝ) + 1 ≤ J := by exact_mod_cast hκ
  have k0 : (0:ℝ) ≤ κ := Nat.cast_nonneg _
  unfold side at a
  split_ifs at a with h1 h2
  · simp at a
  · push_neg at h1
    change (κ:ℝ) ≤ FH.V84T.wrap J (rawk J m 1 s l) ∧ FH.V84T.wrap J (rawk J m 1 s l) ≤ κ + 1
    rw [FH.V84T.wrap_self (by linarith) (by linarith)]
    exact ⟨h1, h2.le⟩
  · simp at a
end FH.I1
#print axioms FH.I1.grid_sum
#print axioms FH.I1.inner_time
