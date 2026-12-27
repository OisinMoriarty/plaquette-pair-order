/-
FH.B_Graph: Lemma B.3 (l. 673) proved for the graphs of FH.B_Defs: bases, slots, one face, distances, recutting keeps the
history of the ends, (B2) after a cut, the drop of the number of full edges. 
-/
import FH.B_Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory
namespace FH.B
open FH FH.Fin Letter

theorem capLetters_spec (rev : Bool) (n : ℤ) (π : ZMod 2) (h : n = -1 ∨ n = 0 ∨ n = 1) :
    (capLetters rev n π).2.n - (capLetters rev n π).1.n = n ∧
    (capLetters rev n π).2.par - (capLetters rev n π).1.par = π := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h with rfl | rfl | rfl <;> rcases h2 π with rfl | rfl <;> cases rev <;> decide

theorem eta_pos : (0 : ℝ) < η := by unfold η; norm_num
theorem eta_val : (η : ℝ) = 1 / 200 := rfl

/-- a slot lies within `η/2` of its base, strictly on one side -/
theorem slot (Q : Box) (j : ℤ) (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ Ms Q.s) :
    0 < η * l / (2 * (Ms Q.s + 1)) ∧ η * l / (2 * (Ms Q.s + 1)) < η / 2 ∧ |capTime Q j l - j| < η / 2 := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast h1
  have hM : (l : ℝ) ≤ Ms Q.s := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 * (Ms Q.s + 1) := by positivity
  have a1 : 0 < η * l / (2 * (Ms Q.s + 1)) := by have := eta_pos; positivity
  have a2 : η * l / (2 * (Ms Q.s + 1)) < η / 2 := by
    rw [div_lt_div_iff₀ hp (by norm_num)]; nlinarith [eta_pos]
  refine ⟨a1, a2, ?_⟩
  unfold capTime
  rw [add_sub_cancel_left, abs_mul]
  have : |(if Q.ph.rev then (-1 : ℝ) else 1)| = 1 := by split <;> simp
  rw [this, one_mul, abs_of_pos a1]; exact a2

/-- **B.3(4)**, distances: two caps of one cut with different (base, rank) are `η/(2(M_s+1))` apart. -/
theorem B_3_4 (Q : Box) (j j' : ℤ) (l l' : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ Ms Q.s) (h1' : 1 ≤ l') (h2' : l' ≤ Ms Q.s)
    (hne : (j, l) ≠ (j', l')) : η / (2 * (Ms Q.s + 1)) ≤ |capTime Q j l - capTime Q j' l'| := by
  have hp : (0 : ℝ) < 2 * (Ms Q.s + 1) := by positivity
  by_cases hj : j = j'
  · subst hj
    have hl : l ≠ l' := fun h => hne (by rw [h])
    have h3 : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
      have : (1 : ℤ) ≤ |(l : ℤ) - l'| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have : capTime Q j l - capTime Q j l' = (if Q.ph.rev then (-1 : ℝ) else 1) * (η / (2 * (Ms Q.s + 1)) * (l - l')) := by
      unfold capTime; field_simp; ring
    rw [this, abs_mul, abs_mul]
    have e : |(if Q.ph.rev then (-1 : ℝ) else 1)| = 1 := by split <;> simp
    have a : 0 < η / (2 * (Ms Q.s + 1)) := div_pos eta_pos hp
    rw [e, one_mul, abs_of_pos a]
    nlinarith
  · have h3 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      have : (1 : ℤ) ≤ |j - j'| := Int.one_le_abs (sub_ne_zero.2 hj)
      exact_mod_cast this
    have s1 := (slot Q j l h1 h2).2.2
    have s2 := (slot Q j' l' h1' h2').2.2
    have a : η / (2 * (Ms Q.s + 1)) ≤ η / 2 := by
      apply div_le_div_of_nonneg_left eta_pos.le (by norm_num)
      have : (0 : ℝ) ≤ Ms Q.s := by positivity
      linarith
    have h4 : |(j : ℝ) - j'| ≤ |capTime Q j l - j| + |capTime Q j l - capTime Q j' l'| + |capTime Q j' l' - j'| := by
      have := abs_sub_le (j : ℝ) (capTime Q j l) j'
      have h5 := abs_sub_le (capTime Q j l) (capTime Q j' l') (j' : ℝ)
      have h6 := abs_sub_comm (j : ℝ) (capTime Q j l); linarith
    rw [eta_val] at *; linarith

/-- **B.3(1)**, distance to the original position; an end is within `1 + η/2` of its original point. -/
theorem B_3_1 {v : Node} {o : End} (h : EndOk v o) : v.site = o.x ∧ |v.time - o.t| ≤ 1 + η / 2 := by
  refine ⟨h.1, ?_⟩
  have he := eta_pos
  match v, h with
  | .station _ j, h => simp only [Node.time]; rw [h.2.2, sub_self, abs_zero]; linarith
  | .phys _ u _ _ _ none, h => simp only [Node.time]; rw [h.2.2, sub_self, abs_zero]; linarith
  | .phys _ u _ _ _ (some j), h =>
    simp only [Node.time]
    obtain ⟨_, h1, h2⟩ := h
    have h3 : |(j : ℝ) - o.t| ≤ 1 := by
      split at h2
      · rw [h2, sub_self, abs_zero]; exact zero_le_one
      · rcases h2 with h2 | h2 <;> rw [h2, abs_le]
        · constructor <;> linarith [Int.floor_le o.t, Int.lt_floor_add_one o.t]
        · constructor <;> linarith [Int.le_ceil o.t, Int.ceil_lt_add_one o.t]
    have := abs_sub_le u j o.t
    linarith

/-- ends of an original edge differ by at most one, in every coordinate -/
theorem kind_dist {p q : End} (h : EdgeKind p q) :
    |p.x.1 - q.x.1| ≤ 1 ∧ |p.x.2 - q.x.2| ≤ 1 ∧ |p.t - q.t| ≤ 1 := by
  rcases h with ⟨j, _, _, h, h1, h2⟩ | ⟨h, j, _, _, h1⟩ | ⟨h, h1⟩
  · unfold adjacent at h
    refine ⟨?_, ?_, by rw [h1, h2, sub_self, abs_zero]; exact zero_le_one⟩ <;> rw [Int.abs_eq_natAbs] <;> omega
  · rw [h]
    refine ⟨by simp, by simp, ?_⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
  · rw [h]
    refine ⟨by simp, by simp, ?_⟩
    rcases h1 with ⟨_, _, h1 | h1⟩ | ⟨_, _, h1 | h1⟩ <;> rw [h1, abs_le] <;> constructor <;>
      first
      | linarith [Int.floor_le q.t, Int.lt_floor_add_one q.t, Int.le_ceil q.t, Int.ceil_lt_add_one q.t]
      | linarith [Int.floor_le p.t, Int.lt_floor_add_one p.t, Int.le_ceil p.t, Int.ceil_lt_add_one p.t]

/-- **B.3(1)**, second half: every present end is within sup distance `4` of the location of its edge. -/
theorem B_3_1_loc {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {e : ℕ} (he : e ∈ G.E) (b : Bool) :
    |(G.node (G.end_ e b)).site.1 - (G.loc e).x.1| ≤ 4 ∧ |(G.node (G.end_ e b)).site.2 - (G.loc e).x.2| ≤ 4 ∧
    |(G.node (G.end_ e b)).time - (G.loc e).t| ≤ 4 := by
  obtain ⟨h1, h2⟩ := B_3_1 (hG.hist e he b)
  have hk := kind_dist (hG.kind e he)
  have h3 : |(G.end₀ e b).x.1 - (G.loc e).x.1| ≤ 1 ∧ |(G.end₀ e b).x.2 - (G.loc e).x.2| ≤ 1 ∧
      |(G.end₀ e b).t - (G.loc e).t| ≤ 1 := by
    unfold Graph.loc
    generalize G.locHd e = c
    cases b <;> cases c <;> simp only [Graph.end₀, if_true, Bool.false_eq_true, if_false, sub_self, abs_zero]
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact hk
    · rw [abs_sub_comm, abs_sub_comm (G.hd₀ e).x.2, abs_sub_comm (G.hd₀ e).t]; exact hk
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
  rw [h1]
  refine ⟨h3.1.trans (by norm_num), h3.2.1.trans (by norm_num), ?_⟩
  have := abs_sub_le (G.node (G.end_ e b)).time (G.end₀ e b).t (G.loc e).t
  rw [eta_val] at h2; linarith [h3.2.2]

/-! ## Bases -/

theorem excl_floor {t : ℝ} (h : ∀ j : ℤ, η < |t - j|) (j : ℤ) : (j : ℝ) < t → (j : ℝ) + η < t := by
  intro h1; have := h j; rw [abs_of_pos (by linarith)] at this; linarith
theorem excl_ceil {t : ℝ} (h : ∀ j : ℤ, η < |t - j|) (j : ℤ) : t < j → t + η < j := by
  intro h1; have := h j; rw [abs_of_neg (by linarith)] at this; linarith

/-- integer hull of an original edge: both original ends lie in one `[J, J+1]` -/
theorem kind_hull {p q : End} (h : EdgeKind p q) : ∃ J : ℤ, (J : ℝ) ≤ p.t ∧ p.t ≤ J + 1 ∧ J ≤ q.t ∧ q.t ≤ J + 1 ∧
    (p.stat = true → ∃ j : ℤ, p.t = j) ∧ (q.stat = true → ∃ j : ℤ, q.t = j) := by
  rcases h with ⟨j, _, _, _, h1, h2⟩ | ⟨_, j, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨a, b, h1⟩ | ⟨a, b, h1⟩⟩
  · exact ⟨j, by rw [h1], by rw [h1]; linarith, by rw [h2], by rw [h2]; linarith, fun _ => ⟨j, h1⟩, fun _ => ⟨j, h2⟩⟩
  · exact ⟨j, by rw [h1], by rw [h1]; linarith, by rw [h2]; linarith, by rw [h2], fun _ => ⟨j, h1⟩,
      fun _ => ⟨j + 1, by rw [h2]; push_cast; ring⟩⟩
  · exact ⟨j, by rw [h2]; linarith, by rw [h2], by rw [h1], by rw [h1]; linarith,
      fun _ => ⟨j + 1, by rw [h2]; push_cast; ring⟩, fun _ => ⟨j, h1⟩⟩
  · have f1 := Int.floor_le q.t; have f2 := Int.lt_floor_add_one q.t
    have f3 : ((⌈q.t⌉ : ℤ) : ℝ) ≤ ⌊q.t⌋ + 1 := by exact_mod_cast Int.ceil_le_floor_add_one q.t
    have f4 := Int.le_ceil q.t
    refine ⟨⌊q.t⌋, ?_, ?_, f1, f2.le, fun _ => ?_, fun h => by simp [b] at h⟩
    · rcases h1 with h1 | h1 <;> rw [h1]; linarith
    · rcases h1 with h1 | h1 <;> rw [h1]; linarith; exact f3
    · rcases h1 with h1 | h1 <;> exact ⟨_, h1⟩
  · have f1 := Int.floor_le p.t; have f2 := Int.lt_floor_add_one p.t
    have f3 : ((⌈p.t⌉ : ℤ) : ℝ) ≤ ⌊p.t⌋ + 1 := by exact_mod_cast Int.ceil_le_floor_add_one p.t
    have f4 := Int.le_ceil p.t
    refine ⟨⌊p.t⌋, f1, f2.le, ?_, ?_, fun h => by simp [b] at h, fun _ => ?_⟩
    · rcases h1 with h1 | h1 <;> rw [h1]; linarith
    · rcases h1 with h1 | h1 <;> rw [h1]; linarith; exact f3
    · rcases h1 with h1 | h1 <;> exact ⟨_, h1⟩

/-- What `EndOk` gives in the hull `[J,J+1]`: the base of the end is `J` or `J+1`, and the present time is the original
time or within `η/2` of the base. -/
theorem base_hull {Q : Box} {v : Node} {o : End} {J : ℤ} (h : EndOk v o) (h1 : (J : ℝ) ≤ o.t) (h2 : o.t ≤ J + 1)
    (h3 : o.stat = true → ∃ j : ℤ, o.t = j) :
    (baseOf Q v = J ∨ baseOf Q v = J + 1) ∧ (v.time = o.t ∨ |v.time - baseOf Q v| ≤ η / 2) := by
  have key : ∀ j : ℤ, (J : ℝ) ≤ j → (j : ℝ) ≤ J + 1 → j = J ∨ j = J + 1 := by
    intro j a b
    have a' : J ≤ j := by exact_mod_cast a
    have b' : j ≤ J + 1 := by exact_mod_cast b
    omega
  have fl : (⌊o.t⌋ = J ∨ ⌊o.t⌋ = J + 1) ∧ (⌈o.t⌉ = J ∨ ⌈o.t⌉ = J + 1) := by
    have a1 : J ≤ ⌊o.t⌋ := Int.le_floor.2 h1
    have a2 : ⌈o.t⌉ ≤ J + 1 := Int.ceil_le.2 (by push_cast; exact h2)
    have a3 := Int.floor_le_ceil o.t
    omega
  match v, h with
  | .station _ j, h =>
    exact ⟨key j (h.2.2 ▸ h1) (h.2.2 ▸ h2), Or.inl h.2.2.symm⟩
  | .phys _ u _ _ _ none, h =>
    obtain rfl := h.2.2
    refine ⟨?_, Or.inl rfl⟩
    simp only [baseOf]
    split <;> split <;> first | exact fl.1 | exact fl.2
  | .phys _ u _ _ _ (some j), h =>
    refine ⟨?_, Or.inr h.2.1⟩
    simp only [baseOf]
    have h4 := h.2.2
    split at h4
    · exact key j (h4 ▸ h1) (h4 ▸ h2)
    · rcases h4 with h4 | h4 <;> rw [h4]; exacts [fl.1, fl.2]

/-- **B.3(2)**: the base of an end that is inside is inside, at distance more than `η` from both time faces; every slot of
that base is inside, at distance more than `η/2` from both. Needs `len ≥ 1` only. -/
theorem B_3_2 {Q : Box} (hx : Excl Q) (hl : 1 < Q.len) {v : Node} {o : End} (h : EndOk v o) (hin : v.In Q) :
    (Q.t0 + η < baseOf Q v ∧ (baseOf Q v : ℝ) + η < Q.t1) ∧
    ∀ l, 1 ≤ l → l ≤ Ms Q.s → Q.t0 + η / 2 < capTime Q (baseOf Q v) l ∧ capTime Q (baseOf Q v) l + η / 2 < Q.t1 := by
  have x0 : ∀ j : ℤ, η < |Q.t0 - j| := fun j => (hx j).1
  have x1 : ∀ j : ℤ, η < |Q.t1 - j| := fun j => (hx j).2
  have ht : Q.t1 = Q.t0 + Q.len := rfl
  have e0 := eta_pos
  have main : Q.t0 < baseOf Q v ∧ (baseOf Q v : ℝ) < Q.t1 := by
    match v, h, hin with
    | .station _ j, _, hin => exact hin.2
    | .phys _ u _ _ _ (some j), h, hin =>
      have h1 := abs_le.1 h.2.1
      have h2 := hin.2
      simp only [Node.time] at h2
      simp only [baseOf]
      constructor
      · by_contra hc
        rw [not_lt] at hc
        rcases hc.lt_or_eq with hc | hc
        · have := excl_floor x0 j hc; linarith
        · have := x0 j; rw [hc, sub_self, abs_zero] at this; linarith
      · by_contra hc
        rw [not_lt] at hc
        rcases hc.lt_or_eq with hc | hc
        · have := excl_ceil x1 j hc; linarith
        · have := x1 j; rw [hc, sub_self, abs_zero] at this; linarith
    | .phys _ u _ _ _ none, h, hin =>
      have h2 := hin.2
      simp only [Node.time] at h2
      have f1 := Int.floor_le u; have f2 := Int.lt_floor_add_one u
      have f3 := Int.le_ceil u; have f4 := Int.ceil_lt_add_one u
      have f5 : ((⌈u⌉ : ℤ) : ℝ) ≤ ⌊u⌋ + 1 := by exact_mod_cast Int.ceil_le_floor_add_one u
      simp only [baseOf]
      -- if the floor is not inside it is below `t₀`, then the ceiling is inside, and conversely
      have a : ¬ inT Q ⌊u⌋ → inT Q ⌈u⌉ := by
        intro hn
        have : (⌊u⌋ : ℝ) ≤ Q.t0 := by by_contra hc; exact hn ⟨not_le.1 hc, by linarith⟩
        exact ⟨by linarith, by linarith⟩
      have b : ¬ inT Q ⌈u⌉ → inT Q ⌊u⌋ := fun hn => by
        by_contra hc; exact hn (a hc)
      split <;> split
      · next h => exact h
      · next h => exact b h
      · next h => exact h
      · next h => exact a h
  have a1 := excl_ceil x0 _ main.1
  have a2 := excl_floor x1 _ main.2
  refine ⟨⟨a1, a2⟩, fun l h1 h2 => ?_⟩
  have := abs_lt.1 (slot Q (baseOf Q v) l h1 h2).2.2
  constructor <;> linarith

/-- **B.3(3)**: a crossing edge crosses exactly one face. If it is a time face, all bases of inner ends are `⌊t₊⌋` at the final
face and `⌈t₋⌉` at the initial one. -/
theorem B_3_3 {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {Q : Box} (hx : Excl Q) (hl : 1 < Q.len)
    {e : ℕ} (he : e ∈ G.E) {b : Bool} (hc : G.Inner Q e b) :
    (∃! f, Beyond Q (G.node (G.end_ e (!b))) f) ∧
    (Beyond Q (G.node (G.end_ e (!b))) .thi → baseOf Q (G.node (G.end_ e b)) = ⌊Q.t1⌋) ∧
    (Beyond Q (G.node (G.end_ e (!b))) .tlo → baseOf Q (G.node (G.end_ e b)) = ⌈Q.t0⌉) := by
  have x0 : ∀ j : ℤ, η < |Q.t0 - j| := fun j => (hx j).1
  have x1 : ∀ j : ℤ, η < |Q.t1 - j| := fun j => (hx j).2
  have ht : Q.t1 = Q.t0 + Q.len := rfl
  have e0 := eta_pos
  obtain ⟨hin, hout⟩ := hc
  have hi := hG.hist e he b
  have ho := hG.hist e he (!b)
  have hk : EdgeKind (G.end₀ e b) (G.end₀ e (!b)) ∨ EdgeKind (G.end₀ e (!b)) (G.end₀ e b) := by
    have := hG.kind e he
    cases b
    · exact Or.inl this
    · exact Or.inr this
  generalize G.node (G.end_ e b) = v at *
  generalize G.node (G.end_ e (!b)) = w at *
  generalize G.end₀ e b = p at *
  generalize G.end₀ e (!b) = q at *
  have hB := (B_3_2 hx hl hi hin).1
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, (J : ℝ) ≤ p.t ∧ p.t ≤ J + 1 ∧ (J : ℝ) ≤ q.t ∧ q.t ≤ J + 1 ∧
      (p.stat = true → ∃ j : ℤ, p.t = j) ∧ (q.stat = true → ∃ j : ℤ, q.t = j) := by
    rcases hk with hk | hk
    · exact kind_hull hk
    · obtain ⟨J, a, b, c, d, e, f⟩ := kind_hull hk; exact ⟨J, c, d, a, b, f, e⟩
  obtain ⟨p1, p2, q1, q2, ps, qs⟩ := hJ
  have bv := (base_hull (Q := Q) hi p1 p2 ps).1
  have bw := base_hull (Q := Q) ho q1 q2 qs
  -- the outer time lies in the hull up to `η/2`
  have wt : (J : ℝ) - η / 2 ≤ w.time ∧ w.time ≤ J + 1 + η / 2 := by
    rcases bw.2 with h | h
    · rw [h]; constructor <;> linarith
    · have := abs_le.1 h
      rcases bw.1 with h' | h' <;> rw [h'] at this <;> push_cast at this <;> constructor <;> linarith [this.1, this.2]
  have bvr : (J : ℝ) ≤ baseOf Q v ∧ (baseOf Q v : ℝ) ≤ J + 1 := by
    rcases bv with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  have hthi : Q.t1 ≤ w.time → baseOf Q v = ⌊Q.t1⌋ := by
    intro h
    have h1 : Q.t1 < J + 1 := by
      by_contra hc
      rw [not_lt] at hc
      rcases hc.lt_or_eq with hc | hc
      · have := excl_floor x1 (J + 1) (by push_cast; exact hc); push_cast at this; linarith
      · have := x1 (J + 1); push_cast at this; rw [← hc, sub_self, abs_zero] at this; linarith
    have h2 : ⌊Q.t1⌋ = J := Int.floor_eq_iff.2 ⟨by linarith, h1⟩
    rw [h2]
    rcases bv with h' | h'
    · exact h'
    · have := hB.2; rw [h'] at this; push_cast at this; linarith
  have htlo : w.time ≤ Q.t0 → baseOf Q v = ⌈Q.t0⌉ := by
    intro h
    have h1 : (J : ℝ) < Q.t0 := by
      by_contra hc
      rw [not_lt] at hc
      rcases hc.lt_or_eq with hc | hc
      · have := excl_ceil x0 J hc; linarith
      · have := x0 J; rw [hc, sub_self, abs_zero] at this; linarith
    have h2 : ⌈Q.t0⌉ = J + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [h2]
    rcases bv with h' | h'
    · have := hB.1; rw [h'] at this; linarith
    · exact h'
  refine ⟨?_, hthi, htlo⟩
  have hs : v.site ∈ Q.sites := hin.1
  have h0 := hin.2
  have mem : ∀ x : Site, x ∈ Q.sites ↔ (Q.x1 ≤ x.1 ∧ x.1 < Q.x1 + Q.L1) ∧ Q.x2 ≤ x.2 ∧ x.2 < Q.x2 + Q.L2 := by
    intro x; simp only [Box.sites, Finset.mem_product, Finset.mem_Ico]
  rw [mem] at hs
  by_cases hsite : w.site ∈ Q.sites
  · -- crossing in time
    have hs' := (mem _).1 hsite
    have h1 : ¬ (Q.t0 < w.time ∧ w.time < Q.t1) := fun h => hout ⟨hsite, h⟩
    have ns : ¬ Beyond Q w .x1lo ∧ ¬ Beyond Q w .x1hi ∧ ¬ Beyond Q w .x2lo ∧ ¬ Beyond Q w .x2hi := by
      simp only [Beyond]; omega
    by_cases h2 : w.time ≤ Q.t0
    · refine ⟨.tlo, h2, fun f hf => ?_⟩
      cases f with
      | tlo => rfl
      | thi => simp only [Beyond] at hf; linarith
      | x1lo => exact absurd hf ns.1
      | x1hi => exact absurd hf ns.2.1
      | x2lo => exact absurd hf ns.2.2.1
      | x2hi => exact absurd hf ns.2.2.2
    · have h3 : Q.t1 ≤ w.time := by by_contra hc; exact h1 ⟨not_le.1 h2, not_le.1 hc⟩
      refine ⟨.thi, h3, fun f hf => ?_⟩
      cases f with
      | thi => rfl
      | tlo => exact absurd hf h2
      | x1lo => exact absurd hf ns.1
      | x1hi => exact absurd hf ns.2.1
      | x2lo => exact absurd hf ns.2.2.1
      | x2hi => exact absurd hf ns.2.2.2
  · -- crossing in space: the edge is horizontal, both bases are the same integer
    have hpq : p.x ≠ q.x := by
      intro h; apply hsite; rw [ho.1, ← h, ← hi.1]; exact hin.1
    obtain ⟨j, ad, hj1, hj2, st1, st2⟩ : ∃ j : ℤ, adjacent p.x q.x ∧ p.t = j ∧ q.t = j ∧ p.stat = true ∧ q.stat = true := by
      rcases hk with hk | hk <;> rcases hk with ⟨j, s1, s2, a, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨j, a, h1, h2, s1, s2⟩
      · exact absurd h hpq
      · exact absurd h hpq
      · exact ⟨j, by unfold adjacent at a ⊢; omega, h2, h1, s2, s1⟩
      · exact absurd h.symm hpq
      · exact absurd h.symm hpq
    have bj : ∀ {v : Node} {o : End}, EndOk v o → o.t = j → o.stat = true → baseOf Q v = j ∧ |v.time - j| ≤ η / 2 := by
      intro v o h1 h2 h3
      have cast : ∀ i : ℤ, o.t = i → i = j := fun i hi => by
        have : (i : ℝ) = j := by rw [← hi, h2]
        exact_mod_cast this
      match v, h1 with
      | .station _ i, h1 =>
        have := cast i h1.2.2; subst this
        exact ⟨rfl, by simp only [Node.time, sub_self, abs_zero]; linarith⟩
      | .phys _ u _ _ _ none, h1 => have := h1.2.1; rw [h3] at this; simp at this
      | .phys _ u _ _ _ (some i), h1 =>
        have h4 := h1.2.2
        rw [h3] at h4
        have := cast i (by simpa using h4); subst this
        exact ⟨rfl, h1.2.1⟩
    have b1 := bj hi hj1 st1
    have b2 := bj ho hj2 st2
    rw [b1.1] at hB
    have h3 := abs_le.1 b2.2
    have nt : ¬ Beyond Q w .tlo ∧ ¬ Beyond Q w .thi := by
      simp only [Beyond, not_le]; constructor <;> linarith [hB.1, hB.2]
    rw [mem] at hsite
    unfold adjacent at ad
    rw [← hi.1, ← ho.1] at ad
    have : ∃ f, Beyond Q w f ∧ f.temporal = false := by
      by_cases a1 : w.site.1 < Q.x1; exact ⟨.x1lo, a1, rfl⟩
      by_cases a2 : Q.x1 + Q.L1 ≤ w.site.1; exact ⟨.x1hi, a2, rfl⟩
      by_cases a3 : w.site.2 < Q.x2; exact ⟨.x2lo, a3, rfl⟩
      by_cases a4 : Q.x2 + Q.L2 ≤ w.site.2; exact ⟨.x2hi, a4, rfl⟩
      exact absurd ⟨⟨by omega, by omega⟩, by omega, by omega⟩ hsite
    obtain ⟨f, hf, _⟩ := this
    refine ⟨f, hf, fun f' hf' => ?_⟩
    cases f <;> cases f' <;> first
      | rfl
      | exact absurd hf' nt.1
      | exact absurd hf' nt.2
      | exact absurd hf nt.1
      | exact absurd hf nt.2
      | (simp only [Beyond] at hf hf'; omega)


/-! ## Recutting: histories, (B2), number of edges -/

theorem innerB_spec {G : Graph} {Q : Box} {e : ℕ} (h : e ∈ G.crossing Q) : e ∈ G.E ∧ G.Inner Q e (G.innerB Q e) := by
  classical
  simp only [Graph.crossing, Finset.mem_filter] at h
  refine ⟨h.1, ?_⟩
  unfold Graph.innerB
  split
  · next h' => exact h'
  · next h' => exact h.2.resolve_left h'

theorem not_full_of_crossing {G : Graph} {Q : Box} {e : ℕ} (h : e ∈ G.crossing Q) : ¬ G.Full Q e := by
  obtain ⟨_, h1, h2⟩ := innerB_spec h
  intro hf
  cases hb : G.innerB Q e <;> rw [hb] at h2
  · exact h2 hf.2
  · exact h2 hf.1

section recut
variable {R : Node → Prop} {G : Graph} {Q : Box} {rk : RankRule}

/-- an end that is not the inner end of a crossing edge is untouched -/
theorem recut_end (hG : GraphOk R G) {e : ℕ} (he : e ∈ G.E) {b : Bool} (h : ¬ (e ∈ G.crossing Q ∧ b = G.innerB Q e)) :
    (recut rk Q G).end_ e b = G.end_ e b ∧ (recut rk Q G).node (G.end_ e b) = G.node (G.end_ e b) := by
  constructor
  · cases b <;> simp only [recut, Graph.end_, if_true, Bool.false_eq_true, if_false] <;> rw [if_neg]
    · exact fun h' => h ⟨h'.1, h'.2.symm⟩
    · exact fun h' => h ⟨h'.1, h'.2.symm⟩
  · cases hv : G.end_ e b with
    | orig i => rfl
    | cap e' b' =>
      obtain ⟨rfl, rfl⟩ := hG.names e he b e' b' hv
      simp only [recut]; rw [if_neg h]

theorem recut_inner {e : ℕ} (h : e ∈ G.crossing Q) :
    (recut rk Q G).end_ e (G.innerB Q e) = .cap e (G.innerB Q e) ∧
    (recut rk Q G).node (.cap e (G.innerB Q e)) = G.capNode Q e (rk Q G e) := by
  constructor
  · cases hb : G.innerB Q e <;> simp [recut, Graph.end_, h, hb]
  · simp [recut, h]

/-- the base of a cap is the recorded base of the old end: it never changes after the first cut -/
theorem base_hist {v : Node} {o : End} (h : EndOk v o) :
    if o.stat then o.t = baseOf Q v else baseOf Q v = ⌊o.t⌋ ∨ baseOf Q v = ⌈o.t⌉ := by
  match v, h with
  | .station _ j, h => rw [h.2.1]; simpa [baseOf] using h.2.2
  | .phys _ u _ _ _ none, h =>
    rw [h.2.1]; obtain rfl := h.2.2
    simp only [Bool.false_eq_true, if_false, baseOf]
    split <;> split <;> simp
  | .phys _ u _ _ _ (some j), h => simpa [baseOf] using h.2.2

/-- **B.3(1)** after a cut: the relation of every end to its original point is kept. -/
theorem recut_hist (hG : GraphOk R G) (hr : ∀ e ∈ G.crossing Q, 1 ≤ rk Q G e ∧ rk Q G e ≤ Ms Q.s) :
    ∀ e ∈ (recut rk Q G).E, ∀ b, EndOk ((recut rk Q G).node ((recut rk Q G).end_ e b)) ((recut rk Q G).end₀ e b) := by
  classical
  intro e he b
  have heE : e ∈ G.E := (Finset.mem_filter.1 he).1
  have h0 : (recut rk Q G).end₀ e b = G.end₀ e b := rfl
  rw [h0]
  by_cases h : e ∈ G.crossing Q ∧ b = G.innerB Q e
  · obtain ⟨h1, rfl⟩ := h
    rw [(recut_inner h1).1, (recut_inner h1).2]
    have h2 := hG.hist e heE (G.innerB Q e)
    refine ⟨h2.1, ?_⟩
    exact ⟨(slot Q _ _ (hr e h1).1 (hr e h1).2).2.2.le, base_hist h2⟩
  · rw [(recut_end hG heE h).1, (recut_end hG heE h).2]
    exact hG.hist e heE b

/-- the base of a station end or cap end is unchanged by a cut -/
theorem recut_base {e : ℕ} (h : e ∈ G.crossing Q) (Q' : Box) :
    baseOf Q' ((recut rk Q G).node ((recut rk Q G).end_ e (G.innerB Q e))) = baseOf Q (G.inner Q e) := by
  rw [(recut_inner h).1, (recut_inner h).2]; rfl

/-- **B.3(5)**: (B2) holds at every node of `G_Q`: at a cap by the choice of its letters, elsewhere because no edge is lost. -/
theorem recut_rule (hG : GraphOk R G) : ∀ v ∈ (recut rk Q G).V, R ((recut rk Q G).node v) →
    (∀ e ∈ G.crossing Q, v ≠ .cap e (G.innerB Q e)) ∨ (∃ e ∈ G.crossing Q, v = .cap e (G.innerB Q e)) →
    (recut rk Q G).Local v := by
  classical
  intro v hv hR hcase
  rcases hcase with hcase | ⟨e, he, rfl⟩
  · -- an old node, outside `Q`
    have hv' : v ∈ G.V ∧ ¬ (G.node v).In Q := by
      rcases Finset.mem_union.1 hv with h | h
      · exact Finset.mem_filter.1 h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h; exact absurd rfl (hcase e he)
    have hn : (recut rk Q G).node v = G.node v := by
      cases v with
      | orig i => rfl
      | cap e b =>
        simp only [recut]; rw [if_neg]
        rintro ⟨h1, rfl⟩; exact hcase e h1 rfl
    rw [hn] at hR
    have hL := hG.rule v hv'.1 hR
    have ends : ∀ e ∈ G.E, (G.Full Q e → G.hd e ≠ v ∧ G.tl e ≠ v) ∧
        ((recut rk Q G).hd e = v ↔ G.hd e = v) ∧ ((recut rk Q G).tl e = v ↔ G.tl e = v) := by
      intro e he
      refine ⟨fun hf => ⟨fun h => hv'.2 (h ▸ hf.2), fun h => hv'.2 (h ▸ hf.1)⟩, ?_, ?_⟩
      · by_cases h : e ∈ G.crossing Q ∧ true = G.innerB Q e
        · have h1 := (recut_inner (rk := rk) h.1).1
          rw [← h.2] at h1
          have h2 := (innerB_spec h.1).2.1
          rw [← h.2] at h2
          constructor
          · intro h3; exact absurd (h3.symm.trans h1) (h.2 ▸ hcase e h.1)
          · intro h3; exact absurd (h3 ▸ h2) hv'.2
        · have := (recut_end (rk := rk) hG he h).1
          simp only [Graph.end_, if_true] at this; rw [this]
      · by_cases h : e ∈ G.crossing Q ∧ false = G.innerB Q e
        · have h1 := (recut_inner (rk := rk) h.1).1
          rw [← h.2] at h1
          have h2 := (innerB_spec h.1).2.1
          rw [← h.2] at h2
          constructor
          · intro h3; exact absurd (h3.symm.trans h1) (h.2 ▸ hcase e h.1)
          · intro h3; exact absurd (h3 ▸ h2) hv'.2
        · have := (recut_end (rk := rk) hG he h).1
          simp only [Graph.end_, Bool.false_eq_true, if_false] at this; rw [this]
    have e1 : (recut rk Q G).inflow v = G.inflow v := by
      unfold Graph.inflow
      show ∑ e ∈ G.E.filter _, _ = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨a, b, c⟩ := ends e he
      by_cases hf : G.Full Q e
      · rw [if_neg (not_not.2 hf), if_neg (a hf).1, if_neg (a hf).2]; rfl
      · rw [if_pos hf]; simp only [b, c]; rfl
    have e2 : (recut rk Q G).parAt v = G.parAt v := by
      unfold Graph.parAt
      show ∑ e ∈ G.E.filter _, _ = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨a, b, c⟩ := ends e he
      by_cases hf : G.Full Q e
      · rw [if_neg (not_not.2 hf), if_neg (a hf).1, if_neg (a hf).2]; rfl
      · rw [if_pos hf]; simp only [b, c]; rfl
    unfold Graph.Local
    rw [e1, e2, hn]; exact hL
  · -- a new cap: its only edge is `e`
    have heE := (innerB_spec he).1
    have heE' : e ∈ (recut rk Q G).E := Finset.mem_filter.2 ⟨heE, not_full_of_crossing he⟩
    have only : ∀ e' ∈ (recut rk Q G).E, ∀ b, (recut rk Q G).end_ e' b = .cap e (G.innerB Q e) → e' = e ∧ b = G.innerB Q e := by
      intro e' he' b h
      have he'E := (Finset.mem_filter.1 he').1
      by_cases hc : e' ∈ G.crossing Q ∧ b = G.innerB Q e'
      · obtain ⟨h1, rfl⟩ := hc
        rw [(recut_inner h1).1] at h
        injection h with h2 h3; subst h2; exact ⟨rfl, rfl⟩
      · rw [(recut_end hG he'E hc).1] at h
        obtain ⟨a, b⟩ := hG.names e' he'E _ _ _ h
        exact ⟨a.symm, b.symm⟩
    have spec := capLetters_spec Q.ph.rev (G.sne Q e) (G.pe e) (by
      have := hG.lab e heE
      unfold Graph.sne; split <;> omega)
    have hin := (recut_inner (rk := rk) he).1
    unfold Graph.Local
    rw [(recut_inner he).2]
    simp only [Graph.capNode, Node.dn, Node.src, Node.dpar, sub_zero, spec.1, spec.2]
    unfold Graph.inflow Graph.parAt
    constructor
    · rw [Finset.sum_eq_single_of_mem e heE']
      · cases hb : G.innerB Q e <;> rw [hb] at hin only <;> simp only [Graph.end_, if_true, Bool.false_eq_true, if_false] at hin
        · have : (recut rk Q G).hd e ≠ .cap e false := fun h => by simpa using (only e heE' true h).2
          rw [if_neg this, if_pos hin]; simp [Graph.sne, hb]; rfl
        · have : (recut rk Q G).tl e ≠ .cap e true := fun h => by simpa using (only e heE' false h).2
          rw [if_neg this, if_pos hin]; simp [Graph.sne, hb]; rfl
      · intro e' he' hne
        have a1 : (recut rk Q G).hd e' ≠ .cap e (G.innerB Q e) := fun h => hne (only e' he' true h).1
        have a2 : (recut rk Q G).tl e' ≠ .cap e (G.innerB Q e) := fun h => hne (only e' he' false h).1
        rw [if_neg a1, if_neg a2, sub_zero]
    · rw [Finset.sum_eq_single_of_mem e heE']
      · cases hb : G.innerB Q e <;> rw [hb] at hin only <;> simp only [Graph.end_, if_true, Bool.false_eq_true, if_false] at hin
        · have : (recut rk Q G).hd e ≠ .cap e false := fun h => by simpa using (only e heE' true h).2
          rw [if_neg this, if_pos hin, zero_add]; rfl
        · have : (recut rk Q G).tl e ≠ .cap e true := fun h => by simpa using (only e heE' false h).2
          rw [if_neg this, if_pos hin, add_zero]; rfl
      · intro e' he' hne
        have a1 : (recut rk Q G).hd e' ≠ .cap e (G.innerB Q e) := fun h => hne (only e' he' true h).1
        have a2 : (recut rk Q G).tl e' ≠ .cap e (G.innerB Q e) := fun h => hne (only e' he' false h).1
        rw [if_neg a1, if_neg a2, add_zero]

/-- **Recutting stays in the class of B.D3** (Lemma B.3, items 1 and 5 together), so a graph can be cut any number of times, by
cubes of any phase. `R` is the domain predicate; it must not lose nodes, i.e. it holds for no node that is replaced only. -/
theorem recut_ok (hG : GraphOk R G) (hx : Excl Q) (hl : 1 < Q.len)
    (hr : ∀ e ∈ G.crossing Q, 1 ≤ rk Q G e ∧ rk Q G e ≤ Ms Q.s)
    (hinj : ∀ e ∈ G.crossing Q, ∀ e' ∈ G.crossing Q, rk Q G e = rk Q G e' → e = e') : GraphOk R (recut rk Q G) := by
  classical
  have hE : ∀ e, e ∈ (recut rk Q G).E ↔ e ∈ G.E ∧ ¬ G.Full Q e := fun e => Finset.mem_filter
  have only : ∀ e' ∈ G.E, ∀ b e b₀, (recut rk Q G).end_ e' b = .cap e b₀ → e = e' ∧ b₀ = b := by
    intro e' he' b e b₀ h
    by_cases hc : e' ∈ G.crossing Q ∧ b = G.innerB Q e'
    · obtain ⟨h1, rfl⟩ := hc
      rw [(recut_inner h1).1] at h
      injection h with h2 h3; exact ⟨h2.symm, h3.symm⟩
    · rw [(recut_end hG he' hc).1] at h
      exact hG.names e' he' _ _ _ h
  -- the nodes of the new graph: old ones outside, unchanged, or new caps
  have hV : ∀ v ∈ (recut rk Q G).V, (∃ e ∈ G.crossing Q, v = .cap e (G.innerB Q e)) ∨
      (v ∈ G.V ∧ ¬ (G.node v).In Q ∧ (recut rk Q G).node v = G.node v ∧ ∀ e ∈ G.crossing Q, v ≠ .cap e (G.innerB Q e)) := by
    intro v hv
    by_cases hc : ∃ e ∈ G.crossing Q, v = .cap e (G.innerB Q e)
    · exact Or.inl hc
    · push_neg at hc
      rcases Finset.mem_union.1 hv with h | h
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        refine Or.inr ⟨h1, h2, ?_, hc⟩
        cases v with
        | orig i => rfl
        | cap e b => simp only [recut]; rw [if_neg]; rintro ⟨h3, rfl⟩; exact hc e h3 rfl
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h; exact absurd rfl (hc e he)
  -- incidence of old nodes is unchanged
  have inc : ∀ v ∈ G.V, ¬ (G.node v).In Q → (∀ e ∈ G.crossing Q, v ≠ .cap e (G.innerB Q e)) → ∀ e ∈ G.E, ∀ b,
      ((recut rk Q G).end_ e b = v ↔ G.end_ e b = v) := by
    intro v _ hout hc e he b
    by_cases h : e ∈ G.crossing Q ∧ b = G.innerB Q e
    · obtain ⟨h1, rfl⟩ := h
      rw [(recut_inner h1).1]
      exact ⟨fun h => absurd h.symm (hc e h1), fun h => absurd (h ▸ (innerB_spec h1).2.1) hout⟩
    · rw [(recut_end hG he h).1]
  have endsV : ∀ e ∈ G.E, ∀ b, G.end_ e b ∈ G.V := fun e he b => by
    cases b; exacts [(hG.ends e he).1, (hG.ends e he).2]
  have capin : ∀ e ∈ G.crossing Q, (G.capNode Q e (rk Q G e)).In Q := by
    intro e he
    obtain ⟨h1, h2, _⟩ := innerB_spec he
    have h3 := (B_3_2 hx hl (hG.hist e h1 _) h2).2 _ (hr e he).1 (hr e he).2
    have := eta_pos
    exact ⟨h2.1, by show Q.t0 < capTime Q (baseOf Q (G.inner Q e)) _; unfold Graph.inner; linarith [h3.1],
      by show capTime Q (baseOf Q (G.inner Q e)) _ < Q.t1; unfold Graph.inner; linarith [h3.2]⟩
  refine ⟨?_, fun e he => hG.lab e ((hE e).1 he).1, fun e he => hG.kind e ((hE e).1 he).1, recut_hist hG hr,
    fun e he b e' b' h => only e ((hE e).1 he).1 b e' b' h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨h1, h2⟩ := (hE e).1 he
    have key : ∀ b, (recut rk Q G).end_ e b ∈ (recut rk Q G).V := by
      intro b
      by_cases h : e ∈ G.crossing Q ∧ b = G.innerB Q e
      · obtain ⟨h3, rfl⟩ := h
        rw [(recut_inner h3).1]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h3)
      · rw [(recut_end hG h1 h).1]
        refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨endsV e h1 b, fun hin => ?_⟩)
        by_cases h4 : (G.node (G.end_ e (!b))).In Q
        · cases b; exacts [h2 ⟨hin, h4⟩, h2 ⟨h4, hin⟩]
        · have hI : G.Inner Q e b := ⟨hin, h4⟩
          have hcr : e ∈ G.crossing Q := by
            refine Finset.mem_filter.2 ⟨h1, ?_⟩
            cases b; exacts [Or.inr hI, Or.inl hI]
          have h5 := (innerB_spec hcr).2
          have : b = G.innerB Q e := by
            by_contra hne
            have : G.innerB Q e = !b := by revert hne; cases b <;> cases G.innerB Q e <;> simp
            rw [this] at h5; exact h4 h5.1
          exact h ⟨hcr, this⟩
    exact ⟨key false, key true⟩
  · intro v hv e b hvb
    rcases hV v hv with ⟨e', he', rfl⟩ | ⟨h1, _, h3, _⟩
    · rw [(recut_inner he').2]; rfl
    · rw [h3]; exact hG.capn v h1 e b hvb
  · intro v hv x u a a' s c h
    rcases hV v hv with ⟨e', he', rfl⟩ | ⟨h1, _, h3, _⟩
    · rw [(recut_inner he').2] at h
      simp only [Graph.capNode, Node.phys.injEq] at h; exact Or.inl h.2.2.2.2.1.symm
    · rw [h3] at h; exact hG.src v h1 _ _ _ _ _ _ h
  · intro v hv hp
    rcases hV v hv with ⟨e, he, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · refine ⟨e, (hE e).2 ⟨(innerB_spec he).1, not_full_of_crossing he⟩, ?_⟩
      have := (recut_inner (rk := rk) he).1
      cases hb : G.innerB Q e <;> rw [hb] at this
      exacts [Or.inl this, Or.inr this]
    · rw [h3] at hp
      obtain ⟨e, he, h5⟩ := hG.inc v h1 hp
      have i := inc v h1 h2 h4 e he
      have nf : ¬ G.Full Q e := fun hf => h2 (by rcases h5 with h5 | h5 <;> rw [← h5]; exacts [hf.1, hf.2])
      exact ⟨e, (hE e).2 ⟨he, nf⟩, h5.imp (i false).2 (i true).2⟩
  · intro v hv x u a a' s j h
    rcases hV v hv with ⟨e, he, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · have h' := h
      rw [(recut_inner he).2] at h'
      simp only [Graph.capNode, Node.phys.injEq] at h'
      refine ⟨h'.2.2.2.2.1.symm, e, ⟨(hE e).2 ⟨(innerB_spec he).1, not_full_of_crossing he⟩, ?_⟩, ?_⟩
      · have := (recut_inner (rk := rk) he).1
        cases hb : G.innerB Q e <;> rw [hb] at this
        exacts [Or.inl this, Or.inr this]
      · rintro e' ⟨he', h5⟩
        rcases h5 with h5 | h5
        · exact (only e' ((hE e').1 he').1 false _ _ h5).1.symm
        · exact (only e' ((hE e').1 he').1 true _ _ h5).1.symm
    · rw [h3] at h
      obtain ⟨s0, e, ⟨he, h5⟩, hu⟩ := hG.cap v h1 _ _ _ _ _ _ h
      have i := fun e he => inc v h1 h2 h4 e he
      have nf : ¬ G.Full Q e := fun hf => h2 (by rcases h5 with h5 | h5 <;> rw [← h5]; exacts [hf.1, hf.2])
      refine ⟨s0, e, ⟨(hE e).2 ⟨he, nf⟩, h5.imp (i e he false).2 (i e he true).2⟩, ?_⟩
      rintro e' ⟨he', h6⟩
      have he'E := ((hE e').1 he').1
      exact hu e' ⟨he'E, h6.imp (i e' he'E false).1 (i e' he'E true).1⟩
  · -- distinct times on one site
    intro v hv v' hv' hne hp hp' hs
    rcases hV v hv with ⟨e, he, rfl⟩ | ⟨h1, h2, h3, h4⟩ <;> rcases hV v' hv' with ⟨e', he', rfl⟩ | ⟨h1', h2', h3', h4'⟩
    · rw [(recut_inner he).2, (recut_inner he').2]
      intro ht
      have hee : e ≠ e' := fun h => hne (by rw [h])
      have h5 := B_3_4 Q (baseOf Q (G.inner Q e)) (baseOf Q (G.inner Q e')) _ _ (hr e he).1 (hr e he).2 (hr e' he').1 (hr e' he').2
        (fun h => hee (hinj e he e' he' (by simpa using (Prod.ext_iff.1 h).2)))
      simp only [Graph.capNode, Node.time] at ht
      rw [ht, sub_self, abs_zero] at h5
      have : 0 < η / (2 * ((Ms Q.s : ℝ) + 1)) := div_pos eta_pos (by positivity)
      linarith
    · rw [(recut_inner he).2, h3'] at hs ⊢
      intro ht
      exact h2' ⟨hs ▸ (capin e he).1, ht ▸ (capin e he).2⟩
    · rw [(recut_inner he').2, h3] at hs ⊢
      intro ht
      exact h2 ⟨hs ▸ (capin e' he').1, ht ▸ (capin e' he').2⟩
    · rw [h3] at hp hs ⊢; rw [h3'] at hp' hs ⊢
      exact hG.dist v h1 v' h1' hne hp hp' hs
  · intro v hv hR
    refine recut_rule hG v hv hR ?_
    by_cases hc : ∃ e ∈ G.crossing Q, v = .cap e (G.innerB Q e)
    · exact Or.inr hc
    · push_neg at hc; exact Or.inl hc

/-- **B.3(6)**: for a domain `D` that contains `Q` (every node in `Q` is in `D`), the number of full edges of `D` drops by exactly
the number of full edges of `Q`. -/
theorem recut_card (hG : GraphOk R G) (hx : Excl Q) (hl : 1 < Q.len)
    (hr : ∀ e ∈ G.crossing Q, 1 ≤ rk Q G e ∧ rk Q G e ≤ Ms Q.s) (D : Box) (hD : ∀ v : Node, v.In Q → v.In D) :
    ((recut rk Q G).full D).card + (G.full Q).card = (G.full D).card := by
  classical
  have h1 : (recut rk Q G).full D = (G.full D).filter fun e => ¬ G.Full Q e := by
    ext e
    simp only [Graph.full, Finset.mem_filter]
    show ((e ∈ G.E.filter fun e => ¬ G.Full Q e) ∧ _) ↔ _
    rw [Finset.mem_filter]
    have key : ∀ (_ : e ∈ G.E) b, ((recut rk Q G).node ((recut rk Q G).end_ e b)).In D ↔ (G.node (G.end_ e b)).In D := by
      intro he b
      by_cases h : e ∈ G.crossing Q ∧ b = G.innerB Q e
      · obtain ⟨h1, rfl⟩ := h
        obtain ⟨_, h2, _⟩ := innerB_spec h1
        rw [(recut_inner h1).1, (recut_inner h1).2]
        have h3 := (B_3_2 hx hl (hG.hist e he _) h2).2 _ (hr e h1).1 (hr e h1).2
        have := eta_pos
        have h4 : (G.capNode Q e (rk Q G e)).In Q := ⟨h2.1,
          by show Q.t0 < capTime Q (baseOf Q (G.inner Q e)) _; unfold Graph.inner; linarith [h3.1],
          by show capTime Q (baseOf Q (G.inner Q e)) _ < Q.t1; unfold Graph.inner; linarith [h3.2]⟩
        exact ⟨fun _ => hD _ h2, fun _ => hD _ h4⟩
      · rw [(recut_end hG he h).1, (recut_end hG he h).2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, (key h1 false).1 h3, (key h1 true).1 h4⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, (key h1 false).2 h3, (key h1 true).2 h4⟩
  have h2 : G.full Q = (G.full D).filter fun e => G.Full Q e := by
    ext e
    simp only [Graph.full, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, hD _ h.2.1, hD _ h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h1, h2, add_comm]
  exact Finset.filter_card_add_filter_neg_card_eq_card _
end recut

/-! ## Cap times and rank order (B3) + (B.4) -/

/-- with one base, time order is rank order in the direct convention and its reverse in the reflected one -/
theorem time_rank (Q : Box) (j : ℤ) (l l' : ℕ) :
    capTime Q j l < capTime Q j l' ↔ if Q.ph.rev then l' < l else l < l' := by
  have hp : (0 : ℝ) < 2 * (Ms Q.s + 1) := by positivity
  have a : 0 < η / (2 * (Ms Q.s + 1)) := div_pos eta_pos hp
  have e : ∀ n : ℕ, η * n / (2 * ((Ms Q.s : ℝ) + 1)) = η / (2 * (Ms Q.s + 1)) * n := fun n => by ring
  unfold capTime
  rw [e, e]
  split
  · rw [← Nat.cast_lt (α := ℝ)]
    constructor <;> intro h <;> nlinarith
  · rw [← Nat.cast_lt (α := ℝ)]
    constructor <;> intro h <;> nlinarith

/-- a strictly ordered list splits at every threshold -/
theorem split_at {α : Type*} (t : α → ℝ) (θ : ℝ) : ∀ L : List α, L.Pairwise (fun a b => t a < t b) →
    L = L.filter (fun a => decide (t a < θ)) ++ L.filter (fun a => decide (θ ≤ t a))
  | [], _ => rfl
  | a :: L, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : t a < θ
    · have ha' : ¬ θ ≤ t a := not_le.2 ha
      simp only [List.filter_cons, ha, ha', decide_true, decide_false, if_true, List.cons_append]
      simpa using split_at t θ L h.2
    · have h1 : (a :: L).filter (fun a => decide (t a < θ)) = [] := by
        refine List.filter_eq_nil_iff.2 fun b hb => ?_
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [ha, fun h2 => ha ((h.1 b hb).trans h2)]
      have h2 : (a :: L).filter (fun a => decide (θ ≤ t a)) = a :: L := by
        refine List.filter_eq_self.2 fun b hb => ?_
        simp only [decide_eq_true_eq]
        rw [not_lt] at ha
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [ha, ha.trans (h.1 b hb).le]
      rw [h1, h2]; rfl

theorem filter_rev {α : Type*} (L : List α) (q : α → Bool) : (L.reverse.filter q).reverse = L.filter q := by
  rw [List.filter_reverse, List.reverse_reverse]

/-- **Lemma B.4 in time**: `L` is the ranked order (B.D3) of the caps of one time face, `rank` numbers it increasingly, all
caps have the base `j`. For every dyadic tile `s` of the face and every time `θ`, the caps of `s` before `θ`, and those from
`θ` on, have net count at most `|net_s| + 1`, in both conventions. -/
theorem B_4_time {α : Type*} [DecidableEq α] {v : α → ℤ} {s t : CapTree α} (hs : Sub s t) {p r : List α} (h : Ranked v t p r)
    (Q : Box) (j : ℤ) (rank : α → ℕ) (hr : (p ++ r).Pairwise fun a b => rank a < rank b) (θ : ℝ) :
    let L := (p ++ r).filter fun a => decide (a ∈ s.caps)
    |((L.filter fun a => decide (capTime Q j (rank a) < θ)).map v).sum| ≤ |(L.map v).sum| + 1 ∧
    |((L.filter fun a => decide (θ ≤ capTime Q j (rank a))).map v).sum| ≤ |(L.map v).sum| + 1 := by
  intro L
  have hL : L.Pairwise fun a b => rank a < rank b := hr.filter _
  cases hrev : Q.ph.rev with
  | false =>
    have h1 : L.Pairwise fun a b => capTime Q j (rank a) < capTime Q j (rank b) :=
      hL.imp fun h => (time_rank Q j _ _).2 (by rw [hrev]; simpa using h)
    exact B_4 hs h _ _ (split_at _ θ L h1)
  | true =>
    have h1 : L.reverse.Pairwise fun a b => capTime Q j (rank a) < capTime Q j (rank b) := by
      rw [List.pairwise_reverse]
      exact hL.imp fun h => (time_rank Q j _ _).2 (by rw [hrev]; simpa using h)
    have h2 := congrArg List.reverse (split_at _ θ _ h1)
    rw [List.reverse_reverse, List.reverse_append, filter_rev, filter_rev] at h2
    exact (B_4 hs h _ _ h2).symm

#print axioms B_3_3
#print axioms recut_ok
#print axioms recut_card
#print axioms B_4_time
end FH.B
