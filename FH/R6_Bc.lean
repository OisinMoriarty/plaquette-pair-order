/-
FH.R6_Bc: **balls of the refined cell complex are connected** (`bconnC`, the clause `bconn` of the class). No axioms, no `sorry`.
-/
import FH.R6_PmC
open FH.C FH.PA FH.PB
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
def co (a : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![a.1, a.2.1, a.2.2]
def pr3 (d J : ℕ) : Fin 3 → ℕ := ![d, d, J]
def hf (o : Option (Fin 3)) (i : Fin 3) : ℝ := (if i = 2 then 1 / 2 else 0) + if o = some i then 1 / 2 else 0
/-- the cell with a lifted position -/
def Lcc (d J : ℕ) [NeZero d] [NeZero J] (m : Fin 3 → ℤ) (o : Option (Fin 3)) : RC d J := ((tp d (m 0, m 1), tj J (m 2)), o)
lemma emod_lift (n : ℕ) [NeZero n] (m : ℤ) : ∃ k : ℤ, (((m % n).toNat : ℕ) : ℝ) = m + n * k := by
  refine ⟨-(m / n), ?_⟩
  have h0 := Int.emod_nonneg m (b := n) (by have := NeZero.pos n; omega)
  have : (((m % n).toNat : ℕ) : ℤ) = m + n * (-(m / n)) := by rw [Int.toNat_of_nonneg h0]; have := Int.emod_add_mul_ediv m n; linarith
  exact_mod_cast this
lemma pos_L (m : Fin 3 → ℤ) (o : Option (Fin 3)) (i : Fin 3) : ∃ k : ℤ, co (pos (Lcc d J m o)) i = m i + hf o i + (pr3 d J i : ℕ) * k := by
  fin_cases i
  · obtain ⟨k, h⟩ := emod_lift d (m 0)
    refine ⟨k, ?_⟩; show (((m 0 % d).toNat : ℕ) : ℝ) + (if o = some 0 then 1 / 2 else 0) = m 0 + ((if (0 : Fin 3) = 2 then 1 / 2 else 0) + if o = some 0 then 1 / 2 else 0) + (d : ℝ) * k
    rw [h, if_neg (by decide : ¬ (0 : Fin 3) = 2)]; ring
  · obtain ⟨k, h⟩ := emod_lift d (m 1)
    refine ⟨k, ?_⟩; show (((m 1 % d).toNat : ℕ) : ℝ) + (if o = some 1 then 1 / 2 else 0) = m 1 + ((if (1 : Fin 3) = 2 then 1 / 2 else 0) + if o = some 1 then 1 / 2 else 0) + (d : ℝ) * k
    rw [h, if_neg (by decide : ¬ (1 : Fin 3) = 2)]; ring
  · obtain ⟨k, h⟩ := emod_lift J (m 2)
    refine ⟨k, ?_⟩; show (((m 2 % J).toNat : ℕ) : ℝ) + 1 / 2 + (if o = some 2 then 1 / 2 else 0) = m 2 + ((if (2 : Fin 3) = 2 then 1 / 2 else 0) + if o = some 2 then 1 / 2 else 0) + (J : ℝ) * k
    rw [h, if_pos rfl]; ring
lemma pr_pos (i : Fin 3) : (0 : ℝ) < (pr3 d J i : ℕ) := by fin_cases i; exacts [dpos (d := d), dpos (d := d), dpos (d := J)]
lemma dP_le {p q : ℝ × ℝ × ℝ} {r : ℝ} : dP d J p q ≤ r ↔ ∀ i, |cdf (pr3 d J i : ℕ) (co p i - co q i)| ≤ r := by
  unfold dP; rw [max_le_iff, max_le_iff]
  refine ⟨fun h i => ?_, fun h => ⟨h 0, h 1, h 2⟩⟩
  fin_cases i; exacts [h.1, h.2.1, h.2.2]
lemma near_L {m : Fin 3 → ℤ} {o : Option (Fin 3)} {a : ℝ × ℝ × ℝ} {r : ℝ} (h : ∀ i, |m i + hf o i - co a i| ≤ r) : dP d J (pos (Lcc d J m o)) a ≤ r := dP_le.2 fun i => by
  obtain ⟨k, e⟩ := pos_L (d := d) (J := J) m o i
  refine (cdf_min (pr_pos i) _ k).trans (le_of_eq_of_le ?_ (h i)); rw [e]; congr 1; ring
lemma touch_L {m m' : Fin 3 → ℤ} {o o' : Option (Fin 3)} (h : ∀ i, |m i + hf o i - (m' i + hf o' i)| ≤ 1 / 2) : dP d J (pos (Lcc d J m o)) (pos (Lcc d J m' o')) ≤ 1 / 2 := dP_le.2 fun i => by
  obtain ⟨k, e⟩ := pos_L (d := d) (J := J) m o i; obtain ⟨k', e'⟩ := pos_L (d := d) (J := J) m' o' i
  refine (cdf_min (pr_pos i) _ (k - k')).trans (le_of_eq_of_le ?_ (h i)); rw [e, e']; congr 1; push_cast; ring
/-- every cell of the ball has a lift near the centre -/
lemma lift_ex (c : RC d J) (a : ℝ × ℝ × ℝ) {r : ℝ} (h : dP d J (pos c) a ≤ r) : ∃ m, c = Lcc d J m c.2 ∧ ∀ i, |m i + hf c.2 i - co a i| ≤ r := by
  have h' := dP_le.1 h
  let v : Fin 3 → ℤ := ![(c.1.1.1 : ℕ), (c.1.1.2 : ℕ), (c.1.2 : ℕ)]
  let k : Fin 3 → ℤ := fun i => round ((co (pos c) i - co a i) / (pr3 d J i : ℕ))
  have e : ∀ i, co (pos c) i = v i + hf c.2 i := fun i => by
    fin_cases i
    · show ((c.1.1.1 : ℕ) : ℝ) + (if c.2 = some 0 then 1 / 2 else 0) = ((((c.1.1.1 : ℕ)) : ℤ) : ℝ) + ((if (0 : Fin 3) = 2 then 1 / 2 else 0) + if c.2 = some 0 then 1 / 2 else 0)
      rw [if_neg (by decide : ¬ (0 : Fin 3) = 2)]; push_cast; ring
    · show ((c.1.1.2 : ℕ) : ℝ) + (if c.2 = some 1 then 1 / 2 else 0) = ((((c.1.1.2 : ℕ)) : ℤ) : ℝ) + ((if (1 : Fin 3) = 2 then 1 / 2 else 0) + if c.2 = some 1 then 1 / 2 else 0)
      rw [if_neg (by decide : ¬ (1 : Fin 3) = 2)]; push_cast; ring
    · show ((c.1.2 : ℕ) : ℝ) + 1 / 2 + (if c.2 = some 2 then 1 / 2 else 0) = ((((c.1.2 : ℕ)) : ℤ) : ℝ) + ((if (2 : Fin 3) = 2 then 1 / 2 else 0) + if c.2 = some 2 then 1 / 2 else 0)
      rw [if_pos rfl]; push_cast; ring
  refine ⟨fun i => v i - (pr3 d J i : ℕ) * k i, ?_, fun i => ?_⟩
  · have z : ∀ (n : ℕ) [NeZero n] (u : Fin n) (k : ℤ), (((((u : ℕ) : ℤ) - n * k) % n).toNat) = (u : ℕ) := fun n _ u k => by
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast u.2)]; simp
    obtain ⟨⟨⟨x, y⟩, t⟩, o⟩ := c
    exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ Prod.mk (Fin.ext (z d x _).symm) (Fin.ext (z d y _).symm)) (Fin.ext (z J t _).symm)) rfl
  · refine le_of_eq_of_le ?_ (h' i); unfold cdf; rw [e]; congr 1; push_cast; simp only [k, e]; ring
theorem bconnB (a : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) : (Bl (d := d) (J := J) a ρ).Nonempty ∧ ∀ x ∈ Bl (d := d) (J := J) a ρ, ∀ y ∈ Bl (d := d) (J := J) a ρ,
    Relation.ReflTransGen (fun u v => v ∈ Bl (d := d) (J := J) a ρ ∧ dP d J (pos u) (pos v) ≤ 1 / 2) x y := by
  classical
  set X := Bl (d := d) (J := J) a ρ with hX
  have mem : ∀ {m o}, (∀ i, |m i + hf o i - co a i| ≤ ρ + 1 / 2) → Lcc d J m o ∈ X := fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, near_L h⟩
  let rel : RC d J → RC d J → Prop := fun u v => u ∈ X ∧ v ∈ X ∧ dP d J (pos u) (pos v) ≤ 1 / 2
  have sy : Symmetric rel := fun u v h => ⟨h.2.1, h.1, by rw [dP_symm]; exact h.2.2⟩
  let n : Fin 3 → ℤ := fun i => round (co a i - hf none i)
  have nn : ∀ i, |n i + hf none i - co a i| ≤ 1 / 2 := fun i => by
    have := abs_sub_round (co a i - hf none i); rw [abs_sub_comm] at this
    refine le_of_eq_of_le ?_ this; congr 1; simp only [n]; ring
  have up : ∀ (m : Fin 3 → ℤ) (i j : Fin 3), ((Function.update m i (m i - 1) j : ℤ) : ℝ) = m j - if i = j then 1 else 0 := fun m i j => by
    by_cases h : i = j
    · subst h; simp
    · rw [Function.update_of_ne (Ne.symm h), if_neg h, sub_zero]
  have up' : ∀ (m : Fin 3 → ℤ) (i j : Fin 3), ((Function.update m i (m i + 1) j : ℤ) : ℝ) = m j + if i = j then 1 else 0 := fun m i j => by
    by_cases h : i = j
    · subst h; simp
    · rw [Function.update_of_ne (Ne.symm h), if_neg h, add_zero]
  have hs : ∀ i j : Fin 3, hf (some i) j = hf none j + if i = j then 1 / 2 else 0 := fun i j => by
    unfold hf; rw [if_neg (by simp : ¬ (none : Option (Fin 3)) = some j)]; by_cases h : i = j <;> simp [h]
  -- base cells
  have base : ∀ (N : ℕ) (m : Fin 3 → ℤ), ∑ i, (m i - n i).natAbs = N → (∀ i, |m i + hf none i - co a i| ≤ ρ + 1 / 2) → Relation.ReflTransGen rel (Lcc d J m none) (Lcc d J n none) := by
    intro N
    induction N with
    | zero =>
      intro m h _
      have : m = n := funext fun i => by have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ _); omega
      rw [this]
    | succ N ih =>
      intro m h hm
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
        by_contra k; push_neg at k; rw [Finset.sum_eq_zero fun i _ => by rw [k i]; simp] at h; omega
      have ni := abs_le.1 (nn i); have mi := abs_le.1 (hm i)
      rcases lt_or_gt_of_ne hi with lt | gt
      · have c : (m i : ℝ) + 1 ≤ n i := by exact_mod_cast lt
        have h1 : ∀ j, |m j + hf (some i) j - co a j| ≤ ρ + 1 / 2 := fun j => by
          rw [hs]; by_cases e : i = j
          · subst e; rw [if_pos rfl, abs_le]; constructor <;> linarith
          · rw [if_neg e, add_zero]; exact hm j
        have h2 : ∀ j, |((Function.update m i (m i + 1) j : ℤ) : ℝ) + hf none j - co a j| ≤ ρ + 1 / 2 := fun j => by
          rw [up']; by_cases e : i = j
          · subst e; rw [if_pos rfl, abs_le]; constructor <;> linarith
          · rw [if_neg e, add_zero]; exact hm j
        refine Relation.ReflTransGen.head (b := Lcc d J m (some i)) ⟨mem hm, mem h1, touch_L fun j => ?_⟩ (Relation.ReflTransGen.head (b := Lcc d J (Function.update m i (m i + 1)) none) ⟨mem h1, mem h2, touch_L fun j => ?_⟩ (ih _ ?_ h2))
        · rw [hs]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
        · rw [hs, up']; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h ⊢
          rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], Function.update_self]
          omega
      · have c : (n i : ℝ) + 1 ≤ m i := by exact_mod_cast gt
        have h1 : ∀ j, |((Function.update m i (m i - 1) j : ℤ) : ℝ) + hf (some i) j - co a j| ≤ ρ + 1 / 2 := fun j => by
          rw [hs, up]; by_cases e : i = j
          · subst e; rw [if_pos rfl, if_pos rfl, abs_le]; constructor <;> linarith
          · rw [if_neg e, if_neg e, add_zero, sub_zero]; exact hm j
        have h2 : ∀ j, |((Function.update m i (m i - 1) j : ℤ) : ℝ) + hf none j - co a j| ≤ ρ + 1 / 2 := fun j => by
          rw [up]; by_cases e : i = j
          · subst e; rw [if_pos rfl, abs_le]; constructor <;> linarith
          · rw [if_neg e, sub_zero]; exact hm j
        refine Relation.ReflTransGen.head (b := Lcc d J (Function.update m i (m i - 1)) (some i)) ⟨mem hm, mem h1, touch_L fun j => ?_⟩ (Relation.ReflTransGen.head (b := Lcc d J (Function.update m i (m i - 1)) none) ⟨mem h1, mem h2, touch_L fun j => ?_⟩ (ih _ ?_ h2))
        · rw [hs, up]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
        · rw [hs]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h ⊢
          rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], Function.update_self]
          omega
  have nX : Lcc d J n none ∈ X := mem fun i => (nn i).trans (by linarith)
  have all : ∀ x ∈ X, Relation.ReflTransGen rel x (Lcc d J n none) := fun x hx => by
    obtain ⟨m, e, hm⟩ := lift_ex x a (Finset.mem_filter.1 hx).2
    obtain ⟨z, o⟩ := x
    cases o with
    | none => rw [e]; exact base _ m rfl hm
    | some i =>
      dsimp only at hm e
      have mi := abs_le.1 (hm i); rw [hs, if_pos rfl] at mi
      by_cases s : co a i ≤ m i + hf none i + 1 / 2
      · have h1 : ∀ j, |m j + hf none j - co a j| ≤ ρ + 1 / 2 := fun j => by
          have k := hm j; rw [hs] at k; by_cases e : i = j
          · subst e; rw [abs_le]; constructor <;> linarith
          · rwa [if_neg e, add_zero] at k
        rw [e]; refine Relation.ReflTransGen.head (b := Lcc d J m none) ⟨mem hm, mem h1, touch_L fun j => ?_⟩ (base _ m rfl h1)
        rw [hs]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
      · have h1 : ∀ j, |((Function.update m i (m i + 1) j : ℤ) : ℝ) + hf none j - co a j| ≤ ρ + 1 / 2 := fun j => by
          have k := hm j; rw [hs] at k; rw [up']; by_cases e : i = j
          · subst e; rw [if_pos rfl, abs_le]; constructor <;> linarith
          · rw [if_neg e, add_zero] at k ⊢; exact k
        rw [e]; refine Relation.ReflTransGen.head (b := Lcc d J (Function.update m i (m i + 1)) none) ⟨mem hm, mem h1, touch_L fun j => ?_⟩ (base _ _ rfl h1)
        rw [hs, up']; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  refine ⟨⟨_, nX⟩, fun x hx y hy => ?_⟩
  exact ((all x hx).trans (Relation.ReflTransGen.symmetric sy (all y hy))).mono fun u v h => ⟨h.2.1, h.2.2⟩
theorem bconnC (P : Params) (hor : Bool) (a) (ρ : ℝ) (h : 1 ≤ ρ) : (pmC d J P hor).conn ((pmC d J P hor).B a ρ) := bconnB (d := d) (J := J) a h
end FH.R6
#print axioms FH.R6.bconnC
