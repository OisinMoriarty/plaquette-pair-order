/-
FH.R3_Pot: **a nonzero potential for every condition on potentials.** `pot c X h m` has two kinds of terms: a one-cell term that reads the word at the middle of the cell and the number of
actions in the cell, and a two-cell term `{(x,j-1), (x,j)}` that reads a marker at the integer time `j` (a station). It satisfies the clauses `reads`, `norm`, `periods`, `rev` (R3 form), `refl`,
`nopin`, `meas`, `empty`, `conn`. So none of these clauses, and not all of them together, force a potential to vanish. No axioms, no `sorry`.
-/
import FH.F_Defs
import FH.G_Base
import FH.B_Defs
import FH.Fin_Count
open MeasureTheory
noncomputable section
namespace FH.R3
open FH Letter

/-! ## Runs under maps of sites and under reversal -/
theorem runUnits_append : ∀ (a b : List Unit1) (w : Word), runUnits (a ++ b) w = (runUnits a w).bind (runUnits b)
  | [], _, _ => rfl
  | u :: a, b, w => by
    simp only [List.cons_append, runUnits, Option.bind_assoc]
    congr 1; funext v; exact runUnits_append a b v
theorem flip_app {u : Unit1} {w v : Word} (h : u.app w = some v) : u.flip.app v = some w := by
  unfold Unit1.app at h ⊢
  split_ifs at h with h1
  simp only [Option.some.injEq] at h; subst h
  simp [Unit1.flip, ← h1]
theorem runUnits_flip : ∀ (l : List Unit1) (w v : Word), runUnits l w = some v → runUnits (l.map Unit1.flip).reverse v = some w
  | [], w, v, h => by simpa [runUnits, eq_comm] using h
  | u :: l, w, v, h => by
    simp only [runUnits, Option.bind_eq_some_iff] at h
    obtain ⟨w1, h1, h2⟩ := h
    simp only [List.map_cons, List.reverse_cons, runUnits_append, runUnits_flip l w1 v h2, Option.bind_some, runUnits, flip_app h1]
/-- reversal of one timed action -/
def tflip (a : Timed) : Timed := ⟨-a.t, (a.us.map Unit1.flip).reverse, a.pin⟩
theorem run_flip : ∀ (l : List Timed) (w v : Word), run l w = some v → run (l.map tflip).reverse v = some w
  | [], w, v, h => by simpa [run, eq_comm] using h
  | a :: l, w, v, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨w1, h1, h2⟩ := h
    simp only [List.map_cons, List.reverse_cons, Fin.run_append, run_flip l w1 v h2, Option.bind_some, run, tflip, runUnits_flip _ _ _ h1]
theorem runUnits_off {x : Site} : ∀ (l : List Unit1) (w v : Word), (∀ u ∈ l, u.x ≠ x) → runUnits l w = some v → v x = w x
  | [], w, v, _, h => by simp only [runUnits, Option.some.injEq] at h; rw [h]
  | u :: l, w, v, hx, h => by
    simp only [runUnits, Option.bind_eq_some_iff] at h
    obtain ⟨w1, h1, h2⟩ := h
    rw [runUnits_off l w1 v (fun u hu => hx u (List.mem_cons_of_mem _ hu)) h2]
    unfold Unit1.app at h1; split_ifs at h1; simp only [Option.some.injEq] at h1; subst h1
    exact Function.update_of_ne (hx u List.mem_cons_self).symm _ _
theorem run_off {x : Site} : ∀ (l : List Timed) (w v : Word), (∀ a ∈ l, ∀ u ∈ a.us, u.x ≠ x) → run l w = some v → v x = w x
  | [], w, v, _, h => by simp only [run, Option.some.injEq] at h; rw [h]
  | a :: l, w, v, hx, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨w1, h1, h2⟩ := h
    rw [run_off l w1 v (fun u hu => hx u (List.mem_cons_of_mem _ hu)) h2, runUnits_off _ _ _ (hx a List.mem_cons_self) h1]

/-- a sorted list with pairwise different times is determined by its members -/
theorem chron_eq {l l' : List Timed} (hp : l'.Perm l) (hs : l'.Pairwise fun a b => a.t < b.t) : chron l = l' := by
  have h1 : (chron l).Perm l' := (Fin.chron_perm l).trans hp.symm
  have h2 : (chron l).Pairwise fun a b => a.t < b.t := by
    have h3 : l'.Pairwise fun a b => a.t ≠ b.t := hs.imp fun h => h.ne
    have h4 : (chron l).Pairwise fun a b => a.t ≠ b.t := h1.symm.pairwise h3 fun h => h.symm
    exact ((Fin.chron_sorted l).and h4).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
  haveI : IsAntisymm Timed fun a b => a.t < b.t := ⟨fun a b h h' => absurd (h.trans h') (lt_irrefl _)⟩
  exact List.eq_of_perm_of_sorted h1 h2 hs

/-- **the word of the reversed history** at a time at which nothing acts at `x` -/
theorem wordAt_trev {h : History} (hs : RevSafe h) {s : ℝ} {x : Site} (hx : ∀ a ∈ h.acts, a.t = s → ∀ u ∈ a.us, u.x ≠ x) :
    wordAt h.trev.w h.trev.acts (-s) x = wordAt h.w h.acts s x := by
  classical
  set l := chron h.acts with hl
  have lp : l.Perm h.acts := Fin.chron_perm _
  have ls : l.Pairwise fun a b => a.t < b.t :=
    ((Fin.chron_sorted h.acts).and (lp.symm.pairwise hs.ne fun h => h.symm)).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs.run
  have trevw : h.trev.w = v := by simp [History.trev, hv]
  have treva : h.trev.acts = h.acts.map tflip := rfl
  -- pieces
  set l1 := l.filter fun a => decide (a.t < s)
  set l2 := l.filter fun a => decide (a.t = s)
  set l3 := l.filter fun a => decide (s < a.t)
  have split : l = l1 ++ (l2 ++ l3) := by
    have : ∀ m : List Timed, (m.Pairwise fun a b => a.t < b.t) → m = (m.filter fun a => decide (a.t < s)) ++ ((m.filter fun a => decide (a.t = s)) ++ m.filter fun a => decide (s < a.t)) := by
      intro m hm
      induction m with
      | nil => rfl
      | cons a m ih =>
        obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hm
        have ih := ih h2
        rcases lt_trichotomy a.t s with c | c | c
        · simp only [List.filter_cons, c, c.ne, not_lt.2 c.le, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, List.cons_append]
          rw [← ih]
        · have e : (m.filter fun b => decide (b.t < s)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa [← c] using (h1 b hb).le
          rw [e] at ih
          simp only [List.filter_cons, c, lt_irrefl, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, e, List.nil_append, List.cons_append]
          rw [List.nil_append] at ih; rw [← ih]
        · have e : (m.filter fun b => decide (b.t < s)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa using (c.trans (h1 b hb)).le
          have e' : (m.filter fun b => decide (b.t = s)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa using (c.trans (h1 b hb)).ne'
          rw [e, e'] at ih
          simp only [List.filter_cons, c, c.ne', not_lt.2 c.le, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, e, e', List.nil_append]
          simp only [List.nil_append] at ih; rw [← ih]
    exact this l ls
  have e1 : chron (h.acts.filter fun a => decide (a.t ≤ s)) = l1 ++ l2 := by
    refine chron_eq ?_ ?_
    · have h1 : (l.filter fun a => decide (a.t ≤ s)) = l1 ++ l2 := by
        rw [split, List.filter_append, List.filter_append]
        rw [List.filter_eq_self.2 fun a ha => by simpa using (by simpa using (List.mem_filter.1 ha).2 : a.t < s).le,
          List.filter_eq_self.2 fun a ha => by simpa using (by simpa using (List.mem_filter.1 ha).2 : a.t = s).le,
          List.filter_eq_nil_iff.2 fun a ha => by simpa using (by simpa using (List.mem_filter.1 ha).2 : s < a.t), List.append_nil]
      rw [← h1]; exact lp.filter _
    · rw [split, ← List.append_assoc] at ls; exact (List.pairwise_append.1 ls).1
  have e2 : chron ((h.acts.map tflip).filter fun a => decide (a.t ≤ -s)) = ((l2 ++ l3).map tflip).reverse := by
    have h1 : (l.filter fun a => decide (s ≤ a.t)) = l2 ++ l3 := by
      rw [split, List.filter_append, List.filter_append]
      rw [List.filter_eq_nil_iff.2 fun a ha => by simpa using (by simpa using (List.mem_filter.1 ha).2 : a.t < s),
        List.filter_eq_self.2 fun a ha => by simpa using (by simpa using (List.mem_filter.1 ha).2 : a.t = s).ge,
        List.filter_eq_self.2 fun a ha => by simpa using (by simpa using (List.mem_filter.1 ha).2 : s < a.t).le, List.nil_append]
    refine chron_eq ?_ ?_
    · refine (List.reverse_perm _).trans ?_
      rw [← h1, List.filter_map]
      refine ((lp.filter _).map _).trans (List.Perm.of_eq ?_)
      congr 1; refine List.filter_congr fun a _ => ?_; simp [tflip]
    · rw [List.pairwise_reverse, List.pairwise_map]
      rw [split] at ls
      exact (List.pairwise_append.1 ls).2.1.imp fun h => by simpa [tflip] using h
  -- the runs
  have hr := hv
  rw [← hl, split, Fin.run_append] at hr
  obtain ⟨w1, r1, r2⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨w2, r3, r4⟩ := Option.bind_eq_some_iff.1 (by rwa [Fin.run_append] at r2)
  have r5 := run_flip _ _ _ r2
  unfold wordAt
  rw [treva, trevw, e1, e2, r5, Fin.run_append, r1, Option.bind_some, r3, Option.getD_some, Option.getD_some]
  refine (run_off _ _ _ (fun a ha u hu => ?_) r3).symm
  obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
  exact hx a (lp.subset a1) (by simpa using a2) u hu

/-- image of a unit under a map of the sites -/
def umap (e : Site ≃ Site) (u : Unit1) : Unit1 := ⟨e u.x, u.a, u.a'⟩
def tmap (e : Site ≃ Site) (j : ℤ) (a : Timed) : Timed := ⟨a.t + j, a.us.map (umap e), a.pin⟩
def hmap (e : Site ≃ Site) (j : ℤ) (h : History) : History := ⟨fun x => h.w (e.symm x), h.acts.map (tmap e j)⟩
theorem runUnits_map (e : Site ≃ Site) : ∀ (l : List Unit1) (w : Word), runUnits (l.map (umap e)) (fun x => w (e.symm x)) = (runUnits l w).map fun v x => v (e.symm x)
  | [], _ => rfl
  | u :: l, w => by
    simp only [List.map_cons, runUnits, Unit1.app, umap, Equiv.symm_apply_apply]
    split_ifs with h
    · rw [Option.bind_some, Option.bind_some, ← runUnits_map e l]
      congr 1; funext x
      by_cases hx : x = e u.x
      · subst hx; rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hx, Function.update_of_ne fun h => hx (by rw [← h, Equiv.apply_symm_apply])]
    · rfl
theorem run_map (e : Site ≃ Site) (j : ℤ) : ∀ (l : List Timed) (w : Word), run (l.map (tmap e j)) (fun x => w (e.symm x)) = (run l w).map fun v x => v (e.symm x)
  | [], _ => rfl
  | a :: l, w => by
    simp only [List.map_cons, run, tmap, runUnits_map]
    cases h : runUnits a.us w with
    | none => rfl
    | some v => simp only [Option.map_some, Option.bind_some]; exact run_map e j l v
theorem wordAt_map (e : Site ≃ Site) (j : ℤ) (h : History) (t : ℝ) (x : Site) : wordAt (hmap e j h).w (hmap e j h).acts (t + j) (e x) = wordAt h.w h.acts t x := by
  have h1 : chron ((h.acts.map (tmap e j)).filter fun a => decide (a.t ≤ t + j)) = (chron (h.acts.filter fun a => decide (a.t ≤ t))).map (tmap e j) := by
    unfold chron
    rw [List.map_mergeSort (r := fun a b : Timed => decide (a.t ≤ b.t)) (s := fun a b : Timed => decide (a.t ≤ b.t)) (by intro a _ b _; simp [tmap]), List.filter_map]
    congr 2; refine List.filter_congr fun a _ => ?_; simp [tmap]
  unfold wordAt hmap
  simp only [h1, run_map]
  cases run (chron (h.acts.filter fun a => decide (a.t ≤ t))) h.w <;> simp

/-! ## The potential -/
/-- `a` acts at the site and in the time interval of the cell `z` -/
def inC (z : Cell) (a : Timed) : Prop := a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1
open Classical in
/-- the one-cell term -/
def one (c : ℝ) (h : History) (z : Cell) : ℝ :=
  if ∃ a ∈ h.acts, inC z a ∧ (a.pin = true ∨ a.t = z.2 + 1 / 2) then 0
  else if wordAt h.w h.acts (z.2 + 1 / 2) z.1 = .e then c / (1 + (h.acts.filter fun a => decide (inC z a)).length) else 0
/-- a pin acts in one of the cells of `X` -/
def Pinned (X : Finset Cell) (h : History) : Prop := ∃ z ∈ X, ∃ a ∈ h.acts, inC z a ∧ a.pin = true
/-- `X = {(x,j-1), (x,j)}` with a marker at `(x,j)` -/
def Stn (X : Finset Cell) (m : Marks) : Prop := ∃ (x : Site) (j : ℤ), X = {(x, j - 1), (x, j)} ∧ (x, (j : ℝ)) ∈ m
open Classical in
/-- **the example** -/
def pot (c : ℝ) (X : Finset Cell) (h : History) (m : Marks) : ℝ :=
  (if X.card = 1 then ∑ z ∈ X, one c h z else 0) + if Stn X m ∧ ¬ Pinned X h then c else 0

theorem one_nonneg {c : ℝ} (hc : 0 ≤ c) (h z) : 0 ≤ one c h z := by unfold one; split_ifs <;> positivity
theorem one_le {c : ℝ} (hc : 0 ≤ c) (h z) : one c h z ≤ c := by
  unfold one; split_ifs
  · exact hc
  · exact div_le_self hc (by linarith [Nat.cast_nonneg (α := ℝ) (h.acts.filter fun a => @decide (inC z a) (Classical.propDecidable _)).length])
  · exact hc

/-! ### reads -/
theorem agree_mem {X : Finset Cell} {h h' : History} (hs : AgreeOn X h h') {z : Cell} (hz : z ∈ X) (p : ℝ → Bool → Prop) :
    (∃ a ∈ h.acts, inC z a ∧ p a.t a.pin) → ∃ a ∈ h'.acts, inC z a ∧ p a.t a.pin := by
  classical
  rintro ⟨a, ha, h1, h2⟩
  have e := (hs z hz).2
  have : (a.t, a.us.filter (fun u => u.x = z.1), a.pin) ∈ (h.acts.filter fun a => a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1).map
      (fun a => (a.t, a.us.filter (fun u => u.x = z.1), a.pin)) := List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using h1⟩, rfl⟩
  rw [e] at this
  obtain ⟨b, hb, hb'⟩ := List.mem_map.1 this
  obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
  simp only [Prod.mk.injEq] at hb'
  exact ⟨b, b1, by simpa [inC] using b2, by rw [hb'.1, hb'.2.2]; exact h2⟩
theorem agree_symm {X : Finset Cell} {h h' : History} (hs : AgreeOn X h h') : AgreeOn X h' h := fun z hz => ⟨fun t ht => ((hs z hz).1 t ht).symm, (hs z hz).2.symm⟩
theorem mid_mem (j : ℤ) : (j : ℝ) + 1 / 2 ∈ cellTime j := ⟨by linarith, by linarith⟩
theorem one_reads (c : ℝ) {X : Finset Cell} {h h' : History} (hs : AgreeOn X h h') {z : Cell} (hz : z ∈ X) : one c h z = one c h' z := by
  classical
  have e1 : (∃ a ∈ h.acts, inC z a ∧ (a.pin = true ∨ a.t = z.2 + 1 / 2)) ↔ ∃ a ∈ h'.acts, inC z a ∧ (a.pin = true ∨ a.t = z.2 + 1 / 2) :=
    ⟨agree_mem hs hz fun t p => p = true ∨ t = z.2 + 1 / 2, agree_mem (agree_symm hs) hz fun t p => p = true ∨ t = z.2 + 1 / 2⟩
  have e2 := congrArg List.length (hs z hz).2
  rw [List.length_map, List.length_map] at e2
  have e3 : ∀ k : History, (k.acts.filter fun a => decide (inC z a)).length = (k.acts.filter fun a => a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1).length := fun k => by
    congr 1; refine List.filter_congr fun a _ => ?_; simp only [inC]; congr
  unfold one
  rw [(hs z hz).1 _ (mid_mem z.2), if_congr e1 rfl rfl, e3 h, e3 h', e2]
theorem stn_reads {X : Finset Cell} {m m' : Marks} (h : m.filter (fun p => (p.1, ⌊p.2⌋) ∈ X) = m'.filter fun p => (p.1, ⌊p.2⌋) ∈ X) : Stn X m → Stn X m' := by
  rintro ⟨x, j, rfl, hm⟩
  refine ⟨x, j, rfl, ?_⟩
  have : (x, (j : ℝ)) ∈ m.filter fun p => (p.1, ⌊p.2⌋) ∈ ({(x, j - 1), (x, j)} : Finset Cell) := List.mem_filter.2 ⟨hm, by simp⟩
  rw [h] at this; exact (List.mem_filter.1 this).1
theorem pot_reads (c : ℝ) (X h h' m m') (hs : AgreeOn X h h') (hm : m.filter (fun p => (p.1, ⌊p.2⌋) ∈ X) = m'.filter fun p => (p.1, ⌊p.2⌋) ∈ X) : pot c X h m = pot c X h' m' := by
  classical
  have e1 : Stn X m ↔ Stn X m' := ⟨stn_reads hm, stn_reads hm.symm⟩
  have e2 : ∀ {k k' : History}, AgreeOn X k k' → Pinned X k → Pinned X k' := fun hk ⟨z, hz, a⟩ => ⟨z, hz, agree_mem hk hz (fun _ p => p = true) a⟩
  have e3 : Pinned X h ↔ Pinned X h' := ⟨e2 hs, e2 (agree_symm hs)⟩
  unfold pot
  rw [Finset.sum_congr rfl fun z hz => one_reads c hs hz]
  simp only [e1, e3]

/-! ### covariance -/
/-- how a map of cells acts on the two terms -/
theorem pot_cov {c : ℝ} {X : Finset Cell} {h h' : History} {m m' : Marks} (T : Cell → Cell) (hT : Function.Injective T) (h1 : ∀ z, one c h' (T z) = one c h z)
    (h2 : Stn (X.image T) m' ↔ Stn X m) (h3 : ∀ z, (∃ a ∈ h'.acts, inC (T z) a ∧ a.pin = true) ↔ ∃ a ∈ h.acts, inC z a ∧ a.pin = true) : pot c (X.image T) h' m' = pot c X h m := by
  classical
  have e3 : Pinned (X.image T) h' ↔ Pinned X h := by
    unfold Pinned; constructor
    · rintro ⟨z, hz, a⟩; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact ⟨y, hy, (h3 y).1 a⟩
    · rintro ⟨z, hz, a⟩; exact ⟨T z, Finset.mem_image_of_mem _ hz, (h3 z).2 a⟩
  unfold pot
  rw [Finset.card_image_of_injective _ hT, Finset.sum_image fun a _ b _ h => hT h]
  simp only [h1, h2, e3]

theorem inC_map (e : Site ≃ Site) (j : ℤ) (z : Cell) (a : Timed) : inC (e z.1, z.2 + j) (tmap e j a) ↔ inC z a := by
  unfold inC tmap cellTime
  simp only [Set.mem_Ico, List.mem_map, exists_exists_and_eq_and, umap, EmbeddingLike.apply_eq_iff_eq, Int.cast_add]
  constructor <;> rintro ⟨⟨a1, a2⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
theorem ex_map (e : Site ≃ Site) (j : ℤ) (z : Cell) (h : History) (p q : Timed → Prop) (hpq : ∀ a, p (tmap e j a) ↔ q a) :
    (∃ a ∈ (hmap e j h).acts, inC (e z.1, z.2 + j) a ∧ p a) ↔ ∃ a ∈ h.acts, inC z a ∧ q a := by
  unfold hmap; simp only [List.mem_map, exists_exists_and_eq_and, inC_map, hpq]
theorem one_map (c : ℝ) (e : Site ≃ Site) (j : ℤ) (h : History) (z : Cell) : one c (hmap e j h) (e z.1, z.2 + j) = one c h z := by
  classical
  unfold one
  have e1 := ex_map e j z h (fun a => a.pin = true ∨ a.t = ((z.2 + j : ℤ) : ℝ) + 1 / 2) (fun a => a.pin = true ∨ a.t = z.2 + 1 / 2) fun a => by
    simp only [tmap, Int.cast_add]; constructor <;> rintro (h | h) <;> first | exact Or.inl h | exact Or.inr (by linarith)
  have e2 := wordAt_map e j h (z.2 + 1 / 2) z.1
  have e3 : ((z.2 : ℝ) + 1 / 2 + j) = ((z.2 + j : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
  rw [e3] at e2
  have e4 : ((hmap e j h).acts.filter fun a => decide (inC (e z.1, z.2 + j) a)).length = (h.acts.filter fun a => decide (inC z a)).length := by
    unfold hmap; simp only [List.filter_map, List.length_map]
    congr 1; refine List.filter_congr fun a _ => ?_; simp [inC_map]
  simp only [e1, e2, e4]
theorem pot_map (c : ℝ) (e : Site ≃ Site) (j : ℤ) (X h m) : pot c (X.image fun z => (e z.1, z.2 + j)) (hmap e j h) (m.map fun p => (e p.1, p.2 + j)) = pot c X h m := by
  classical
  have inj : Function.Injective fun z : Cell => ((e z.1, z.2 + j) : Cell) := fun a b h => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, add_left_inj] at h; exact Prod.ext h.1 h.2
  refine pot_cov _ inj (one_map c e j h) ⟨?_, ?_⟩ fun z => ex_map e j z h _ _ fun a => Iff.rfl
  · rintro ⟨x, i, h1, h2⟩
    obtain ⟨p, hp, hp'⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at hp'
    refine ⟨p.1, i - j, Finset.image_injective inj ?_, ?_⟩
    · rw [h1]; simp only [Finset.image_insert, Finset.image_singleton, hp'.1]; rw [show i - j - 1 + j = i - 1 by ring, sub_add_cancel]
    · convert hp using 1; refine Prod.ext rfl ?_; push_cast; linarith [hp'.2]
  · rintro ⟨x, i, rfl, h2⟩
    refine ⟨e x, i + j, ?_, List.mem_map.2 ⟨_, h2, by simp⟩⟩
    simp only [Finset.image_insert, Finset.image_singleton]; rw [show i - 1 + j = i + j - 1 by ring]

theorem inC_flip {h : History} (hs : RevSafe h) {a : Timed} (ha : a ∈ h.acts) (z : Cell) : inC (z.1, -z.2 - 1) (tflip a) ↔ inC z a := by
  unfold inC tflip cellTime
  have h1 := hs.int a ha z.2
  have h2 := hs.int a ha (z.2 + 1); push_cast at h2
  simp only [Set.mem_Ico, List.mem_reverse, List.mem_map, exists_exists_and_eq_and, Unit1.flip, Int.cast_sub, Int.cast_neg, Int.cast_one]
  constructor <;> rintro ⟨⟨a1, a2⟩, h⟩
  · exact ⟨⟨by linarith, lt_of_le_of_ne (by linarith) h2⟩, h⟩
  · exact ⟨⟨by linarith, by linarith [lt_of_le_of_ne a1 h1.symm]⟩, h⟩
theorem ex_flip {h : History} (hs : RevSafe h) (z : Cell) (p q : Timed → Prop) (hpq : ∀ a, p (tflip a) ↔ q a) :
    (∃ a ∈ h.trev.acts, inC (z.1, -z.2 - 1) a ∧ p a) ↔ ∃ a ∈ h.acts, inC z a ∧ q a := by
  have : h.trev.acts = h.acts.map tflip := rfl
  rw [this]; simp only [List.mem_map, exists_exists_and_eq_and]
  exact exists_congr fun a => and_congr_right fun ha => by rw [inC_flip hs ha, hpq]
theorem one_flip (c : ℝ) {h : History} (hs : RevSafe h) (z : Cell) : one c h.trev (z.1, -z.2 - 1) = one c h z := by
  classical
  have m1 : (((-z.2 - 1 : ℤ) : ℝ) + 1 / 2) = -((z.2 : ℝ) + 1 / 2) := by push_cast; ring
  have e1 := ex_flip hs z (fun a => a.pin = true ∨ a.t = ((-z.2 - 1 : ℤ) : ℝ) + 1 / 2) (fun a => a.pin = true ∨ a.t = z.2 + 1 / 2) fun a => by
    simp only [tflip, m1, neg_inj]
  have e4 : (h.trev.acts.filter fun a => decide (inC (z.1, -z.2 - 1) a)).length = (h.acts.filter fun a => decide (inC z a)).length := by
    have : h.trev.acts = h.acts.map tflip := rfl
    rw [this, List.filter_map, List.length_map]
    congr 1; refine List.filter_congr fun a ha => ?_; simp [inC_flip hs ha]
  unfold one
  by_cases hp : ∃ a ∈ h.acts, inC z a ∧ (a.pin = true ∨ a.t = z.2 + 1 / 2)
  · rw [if_pos hp, if_pos (e1.2 hp)]
  · rw [if_neg hp, if_neg fun h => hp (e1.1 h), e4]
    simp only [m1]
    rw [wordAt_trev hs fun a ha ht u hu hx => hp ⟨a, ha, ⟨by rw [ht]; exact mid_mem _, u, hu, hx⟩, Or.inr ht⟩]
theorem pot_rev (c : ℝ) (X h m) (hs : RevSafe h) : pot c (X.image fun z => (z.1, -z.2 - 1)) h.trev (m.map fun p => (p.1, -p.2)) = pot c X h m := by
  classical
  have inj : Function.Injective fun z : Cell => ((z.1, -z.2 - 1) : Cell) := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  refine pot_cov _ inj (one_flip c hs) ⟨?_, ?_⟩ fun z => ex_flip hs z _ _ fun a => Iff.rfl
  · rintro ⟨x, i, h1, h2⟩
    obtain ⟨p, hp, hp'⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at hp'
    refine ⟨x, -i, Finset.image_injective inj ?_, ?_⟩
    · rw [h1]; simp only [Finset.image_insert, Finset.image_singleton]; rw [Finset.pair_comm]; congr 3 <;> ring
    · convert hp using 1; refine Prod.ext hp'.1.symm ?_; push_cast; linarith [hp'.2]
  · rintro ⟨x, i, rfl, h2⟩
    refine ⟨x, -i, ?_, List.mem_map.2 ⟨_, h2, by simp⟩⟩
    simp only [Finset.image_insert, Finset.image_singleton]; rw [Finset.pair_comm]; congr 3 <;> ring

/-! ### size -/
/-- the supports used: one cell, or a cell and its successor in time -/
def Supp (X : Finset Cell) : Prop := (∃ z, X = {z}) ∨ ∃ (x : Site) (j : ℤ), X = {(x, j - 1), (x, j)}
open Classical in
def bet (c : ℝ) (X : Finset Cell) : ℝ := if Supp X then c else 0
theorem stn_card {X : Finset Cell} {m} (h : Stn X m) : X.card = 2 := by
  obtain ⟨x, j, rfl, -⟩ := h; exact Finset.card_pair (by simp)
theorem pot_nonneg {c : ℝ} (hc : 0 ≤ c) (X h m) : 0 ≤ pot c X h m := by
  classical
  unfold pot; refine add_nonneg ?_ (by split_ifs <;> [exact hc; exact le_rfl])
  split_ifs <;> [exact Finset.sum_nonneg fun z _ => one_nonneg hc h z; exact le_rfl]
theorem pot_le {c : ℝ} (hc : 0 ≤ c) (X h m) : |pot c X h m| ≤ bet c X := by
  classical
  rw [abs_of_nonneg (pot_nonneg hc X h m)]
  unfold pot bet
  by_cases h1 : X.card = 1
  · have h2 : ¬ Stn X m := fun h => by have := stn_card h; omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1
    rw [if_pos h1, if_neg fun h => h2 h.1, add_zero, Finset.sum_singleton, if_pos (show Supp {z} from Or.inl ⟨z, rfl⟩)]
    exact one_le hc h z
  · rw [if_neg h1, zero_add]
    by_cases h2 : Stn X m
    · obtain ⟨x, j, rfl, h3⟩ := h2
      rw [if_pos (show Supp {(x, j - 1), (x, j)} from Or.inr ⟨x, j, rfl⟩)]; split_ifs <;> [exact le_rfl; exact hc]
    · rw [if_neg fun h => h2 h.1]; split_ifs <;> [exact hc; exact le_rfl]
theorem diam_le {X : Finset Cell} (h : Supp X) : cdiam X ≤ 1 := by
  unfold cdiam
  refine Finset.sup_le fun z hz => Finset.sup_le fun z' hz' => ?_
  rcases h with ⟨y, rfl⟩ | ⟨x, j, rfl⟩
  · rw [Finset.mem_singleton.1 hz, Finset.mem_singleton.1 hz']; simp [cdist]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> simp [cdist]
theorem bet_sum {c : ℝ} (hc : 0 ≤ c) (z : Cell) (S : Finset (Finset Cell)) (hS : ∀ X ∈ S, z ∈ X) : ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * bet c X ≤ 192 * c := by
  classical
  set T : Finset (Finset Cell) := {{z}, {(z.1, z.2 - 1), (z.1, z.2)}, {(z.1, z.2), (z.1, z.2 + 1)}} with hT
  have h1 : ∀ X ∈ S, Supp X → X ∈ T := by
    intro X hX hs
    have hz := hS X hX
    rcases hs with ⟨y, rfl⟩ | ⟨x, j, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 hz; simp [hT]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [hT, Finset.mem_insert, Finset.mem_singleton]; right; right; simp
      · simp [hT]
  calc ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * bet c X ≤ ∑ X ∈ T, 64 * c := by
        refine (Finset.sum_le_sum (g := fun X => if X ∈ T then 64 * c else 0) fun X hX => ?_).trans ?_
        · by_cases hs : Supp X
          · have d : (cdiam X : ℝ) ≤ 1 := by exact_mod_cast diam_le hs
            show _ ≤ if X ∈ T then 64 * c else 0
            rw [if_pos (h1 X hX hs), bet, if_pos hs]
            gcongr
            calc (1 + (cdiam X : ℝ)) ^ 6 ≤ (1 + 1) ^ 6 := by gcongr
              _ = 64 := by norm_num
          · show _ ≤ if X ∈ T then 64 * c else 0
            rw [bet, if_neg hs, mul_zero]; split_ifs <;> positivity
        · rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun X hX => (Finset.mem_filter.1 hX).2) fun _ _ _ => by positivity
    _ = T.card * (64 * c) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (64 * c) := by gcongr; exact_mod_cast Finset.card_le_three
    _ = 192 * c := by ring

/-! ### pins, empty and disconnected supports -/
theorem pot_nopin (c : ℝ) (X h m) (hp : ∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, ∃ z ∈ X, z.1 = u.x ∧ a.t ∈ cellTime z.2) : pot c X h m = 0 := by
  classical
  obtain ⟨a, ha, h1, u, hu, z, hz, h2, h3⟩ := hp
  have hi : inC z a := ⟨h3, u, hu, h2.symm⟩
  have h4 : ¬ (Stn X m ∧ ¬ Pinned X h) := fun h => h.2 ⟨z, hz, a, ha, hi, h1⟩
  unfold pot
  rw [if_neg h4, add_zero]
  split_ifs with hc
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hc
    rw [Finset.mem_singleton] at hz; subst hz
    rw [Finset.sum_singleton, one, if_pos ⟨a, ha, hi, Or.inl h1⟩]
  · rfl
theorem pot_supp {c : ℝ} (hc : 0 ≤ c) {X : Finset Cell} (hX : ¬ Supp X) (h m) : pot c X h m = 0 := by
  classical
  have := pot_le hc X h m; rw [bet, if_neg hX] at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
theorem supp_conn {X : Finset Cell} (h : Supp X) : B.Conn X := by
  intro z hz z' hz'
  refine Relation.ReflTransGen.single ⟨hz', ?_⟩
  have h1 := diam_le h
  exact (Finset.le_sup (f := fun y' => cdist z y') hz').trans ((Finset.le_sup (f := fun y => X.sup fun y' => cdist y y') hz).trans h1)
theorem supp_ne {X : Finset Cell} (h : Supp X) : X ≠ ∅ := by
  rcases h with ⟨z, rfl⟩ | ⟨x, j, rfl⟩ <;> simp

/-! ### measurability in the times -/
theorem run_congr : ∀ (l l' : List Timed) (w : Word), l.map (·.us) = l'.map (·.us) → run l w = run l' w
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', w, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [run, h.1]; congr 1; funext v; exact run_congr l l' v h.2
open Classical in
/-- what the potential sees of the times: finitely many comparisons -/
def typ (X : Finset Cell) (n : ℕ) (ts : Fin n → ℝ) : (Fin n → X → Bool × Bool × Bool) × (Fin n → Fin n → Bool) :=
  (fun i z => (decide (ts i ∈ cellTime z.1.2), decide (ts i = z.1.2 + 1 / 2), decide (ts i ≤ z.1.2 + 1 / 2)), fun i k => decide (ts i ≤ ts k))
theorem dec_meas {α : Type*} [MeasurableSpace α] {p : α → Prop} (h : MeasurableSet {x | p x}) [∀ x, Decidable (p x)] : Measurable fun x => decide (p x) := by
  refine measurable_to_bool ?_
  convert h using 1; ext x; simp
theorem typ_meas (X n) : Measurable (typ X n) := by
  classical
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun z => ?_) (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_)
  · have m : Measurable fun ts : Fin n → ℝ => ts i := measurable_pi_apply i
    have a1 : MeasurableSet {ts : Fin n → ℝ | ts i ∈ cellTime z.1.2} := m measurableSet_Ico
    have a2 : MeasurableSet {ts : Fin n → ℝ | ts i = z.1.2 + 1 / 2} := m (measurableSet_singleton _)
    have a3 : MeasurableSet {ts : Fin n → ℝ | ts i ≤ z.1.2 + 1 / 2} := m measurableSet_Iic
    exact (dec_meas a1).prodMk ((dec_meas a2).prodMk (dec_meas a3))
  · exact dec_meas (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply k))
/-- the history with labels `us` and times `ts`, its actions listed in the order `l` -/
def hsl (w : Word) {n : ℕ} (us : Fin n → List Unit1 × Bool) (ts : Fin n → ℝ) (l : List (Fin n)) : History := ⟨w, l.map fun i => ⟨ts i, (us i).1, (us i).2⟩⟩
theorem word_typ {w : Word} {n : ℕ} (us : Fin n → List Unit1 × Bool) {ts ts' : Fin n → ℝ} (l : List (Fin n)) {s : ℝ} (h1 : ∀ i, ts i ≤ s ↔ ts' i ≤ s) (h2 : ∀ i k, ts i ≤ ts k ↔ ts' i ≤ ts' k) :
    wordAt (hsl w us ts l).w (hsl w us ts l).acts s = wordAt (hsl w us ts' l).w (hsl w us ts' l).acts s := by
  have key : ∀ t : Fin n → ℝ, (chron ((hsl w us t l).acts.filter fun a => decide (a.t ≤ s))).map (·.us) =
      ((l.filter fun i => decide (t i ≤ s)).mergeSort fun i k => decide (t i ≤ t k)).map fun i => (us i).1 := fun t => by
    unfold chron hsl
    simp only [List.filter_map]
    rw [← List.map_mergeSort (r := fun i k : Fin n => decide (t i ≤ t k)) (fun _ _ _ _ => rfl), List.map_map]
    rfl
  unfold wordAt
  rw [run_congr _ _ _ ((key ts).trans (Eq.trans ?_ (key ts').symm))]
  · rfl
  · simp only [h1, h2]
theorem ex_typ {w : Word} {n : ℕ} (us : Fin n → List Unit1 × Bool) {ts ts' : Fin n → ℝ} (l : List (Fin n)) (z : Cell) (p : ℝ → Bool → Prop) (h1 : ∀ i, ts i ∈ cellTime z.2 ↔ ts' i ∈ cellTime z.2)
    (h2 : ∀ i b, p (ts i) b ↔ p (ts' i) b) : (∃ a ∈ (hsl w us ts l).acts, inC z a ∧ p a.t a.pin) ↔ ∃ a ∈ (hsl w us ts' l).acts, inC z a ∧ p a.t a.pin := by
  unfold hsl inC; simp only [List.mem_map, exists_exists_and_eq_and, h1, h2]
theorem typ_le {X : Finset Cell} {n : ℕ} {ts ts' : Fin n → ℝ} (h : typ X n ts = typ X n ts') (i k) : ts i ≤ ts k ↔ ts' i ≤ ts' k := by
  have := congrFun (congrFun (Prod.ext_iff.1 h).2 i) k; simpa only [typ, decide_eq_decide] using this
theorem pot_typ (c : ℝ) (X : Finset Cell) (w m) {n : ℕ} (us : Fin n → List Unit1 × Bool) {ts ts' : Fin n → ℝ} (l : List (Fin n)) (h : typ X n ts = typ X n ts') :
    pot c X (hsl w us ts l) m = pot c X (hsl w us ts' l) m := by
  classical
  have a1 : ∀ z ∈ X, ∀ i, (ts i ∈ cellTime z.2 ↔ ts' i ∈ cellTime z.2) ∧ (ts i = z.2 + 1 / 2 ↔ ts' i = z.2 + 1 / 2) ∧ (ts i ≤ z.2 + 1 / 2 ↔ ts' i ≤ z.2 + 1 / 2) := fun z hz i => by
    have := congrFun (congrFun (Prod.ext_iff.1 h).1 i) ⟨z, hz⟩
    simpa only [typ, Prod.mk.injEq, decide_eq_decide] using this
  have a3 : Pinned X (hsl w us ts l) ↔ Pinned X (hsl w us ts' l) := by
    unfold Pinned
    exact exists_congr fun z => and_congr_right fun hz => ex_typ us l z (fun _ b => b = true) (fun i => (a1 z hz i).1) fun _ _ => Iff.rfl
  have a4 : ∀ z ∈ X, one c (hsl w us ts l) z = one c (hsl w us ts' l) z := fun z hz => by
    have b1 := ex_typ (w := w) us l z (fun t b => b = true ∨ t = z.2 + 1 / 2) (fun i => (a1 z hz i).1) fun i b => or_congr_right (a1 z hz i).2.1
    have b2 : ((hsl w us ts l).acts.filter fun a => decide (inC z a)).length = ((hsl w us ts' l).acts.filter fun a => decide (inC z a)).length := by
      unfold hsl inC
      simp only [List.filter_map, List.length_map]
      congr 1; refine List.filter_congr fun i _ => ?_; simp only [Function.comp, (a1 z hz i).1]; congr
    unfold one
    rw [word_typ us l (fun i => (a1 z hz i).2.2) (typ_le h), if_congr b1 rfl rfl, b2]
  unfold pot
  rw [Finset.sum_congr rfl a4]; simp only [a3]
/-- a function of finitely many measurable comparisons is measurable -/
theorem meas_of_typ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {T : α → β} (hT : Measurable T) {f : α → ℝ}
    (h : ∀ x y, T x = T y → f x = f y) : Measurable f := by
  have : f = (Function.extend T f 0) ∘ T := by
    funext x
    have : (Function.extend T f 0) (T x) = f x := by
      classical
      rw [Function.extend_def, dif_pos ⟨x, rfl⟩]
      exact h _ _ (Classical.choose_spec (⟨x, rfl⟩ : ∃ a, T a = T x))
    exact this.symm
  rw [this]; exact (measurable_of_countable _).comp hT
theorem pot_meas (c : ℝ) (X w m) (n : ℕ) (us : Fin n → List Unit1 × Bool) : Measurable fun ts : Fin n → ℝ => pot c X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m := by
  simp only [List.ofFn_eq_map]
  exact meas_of_typ (typ_meas X n) fun _ _ h => pot_typ c X w m us (List.finRange n) h
/-- the same for the history written in chronological order -/
theorem pot_meas_chron (c : ℝ) (X w m) (n : ℕ) (us : Fin n → List Unit1 × Bool) : Measurable fun ts : Fin n → ℝ => pot c X ⟨w, chron (List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩)⟩ m := by
  have e : ∀ ts : Fin n → ℝ, (⟨w, chron (List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩)⟩ : History) = hsl w us ts ((List.finRange n).mergeSort fun i k => decide (ts i ≤ ts k)) := fun ts => by
    unfold chron hsl
    rw [List.ofFn_eq_map, ← List.map_mergeSort (r := fun i k : Fin n => decide (ts i ≤ ts k)) (fun _ _ _ _ => rfl)]
  simp only [e]
  refine meas_of_typ (typ_meas X n) fun ts ts' h => ?_
  simp only [typ_le h]
  exact pot_typ c X w m us _ h

/-! ### not zero -/
theorem pot_cell (c : ℝ) (z : Cell) : pot c {z} ⟨fun _ => .e, []⟩ [] = c := by
  have : ¬ Stn {z} [] := by rintro ⟨x, j, -, h⟩; simp at h
  simp [pot, one, this, wordAt, chron, run]
/-- it reads the word -/
theorem pot_cell_d (c : ℝ) (z : Cell) : pot c {z} ⟨fun _ => .d, []⟩ [] = 0 := by
  have : ¬ Stn {z} [] := by rintro ⟨x, j, -, h⟩; simp at h
  simp [pot, one, this, wordAt, chron, run]
/-- it reads a marker at an integer time -/
theorem pot_stn (c : ℝ) (x : Site) (j : ℤ) (h : History) (hp : ∀ a ∈ h.acts, a.pin = false) : pot c {(x, j - 1), (x, j)} h [(x, (j : ℝ))] = c := by
  have h1 : Stn {(x, j - 1), (x, j)} [(x, (j : ℝ))] := ⟨x, j, rfl, by simp⟩
  have h2 : ¬ Pinned {(x, j - 1), (x, j)} h := by rintro ⟨z, -, a, ha, -, h⟩; rw [hp a ha] at h; exact absurd h (by simp)
  unfold pot
  rw [if_neg (by rw [stn_card h1]; norm_num), if_pos ⟨h1, h2⟩, zero_add]

#print axioms wordAt_trev
#print axioms pot_map
#print axioms pot_rev
#print axioms pot_meas
#print axioms pot_meas_chron
end FH.R3
