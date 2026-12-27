/-
FH.R7_Word: words on a rectangle and ordinary moves: exchange of letters, removal of singles, standardisation (Lemma D.2 and the word part of Lemma D.3, l. 3109-3131), with a simpler
canonical state than the text: at most one `c` and one `s` (`Red`), every other letter a blank. No reserved positions. No axioms, no `sorry`.
-/
import FH.Fin_Count
noncomputable section
namespace FH.R7
open FH FH.Fin
local instance : Fintype Letter := ⟨{.e, .d, .c, .s}, fun x => by cases x <;> decide⟩

/-! ## Lists of free events -/
def go : List FreeEvent → Word → Option Word
  | [], w => some w
  | e :: l, w => (runUnits e.units w).bind (go l)
theorem go_append : ∀ (l₁ l₂ : List FreeEvent) (w : Word), go (l₁ ++ l₂) w = (go l₁ w).bind (go l₂)
  | [], _, _ => rfl
  | e :: l, l₂, w => by
    simp only [List.cons_append, go]
    cases runUnits e.units w with
    | none => rfl
    | some v => simpa using go_append l l₂ v
def pins (l : List FreeEvent) : ℕ := l.countP FreeEvent.isPin
/-- from `w` to `w'` by at most `k` free events in `R`, at most `p` of them pins -/
def Reach (R : Finset Site) (k p : ℕ) (w w' : Word) : Prop :=
  ∃ l : List FreeEvent, (∀ e ∈ l, e.ok R) ∧ l.length ≤ k ∧ pins l ≤ p ∧ go l w = some w'
variable {R : Finset Site} {k k' p p' : ℕ} {w w' w'' : Word}
theorem Reach.refl (w : Word) : Reach R 0 0 w w := ⟨[], by simp, le_rfl, le_rfl, rfl⟩
theorem Reach.mono (h : Reach R k p w w') (h1 : k ≤ k') (h2 : p ≤ p') : Reach R k' p' w w' := by
  obtain ⟨l, a, b, c, d⟩ := h; exact ⟨l, a, b.trans h1, c.trans h2, d⟩
theorem Reach.trans (h : Reach R k p w w') (h' : Reach R k' p' w' w'') : Reach R (k + k') (p + p') w w'' := by
  obtain ⟨l, a, b, c, d⟩ := h; obtain ⟨l', a', b', c', d'⟩ := h'
  refine ⟨l ++ l', fun e he => (List.mem_append.1 he).elim (a e) (a' e), by rw [List.length_append]; omega, ?_, by rw [go_append, d]; exact d'⟩
  unfold pins at *; rw [List.countP_append]; omega
theorem Reach.tr0 (h : Reach R k 0 w w') (h' : Reach R k' 0 w' w'') : Reach R (k + k') 0 w w'' := h.trans h'

def adj (x y : Site) : Prop := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1
theorem adj_comm {x y : Site} (h : adj x y) : adj y x := by unfold adj at *; omega
theorem adj_ne {x y : Site} (h : adj x y) : x ≠ y := by rintro rfl; simp [adj] at h
theorem adj_nbr {x y : Site} (h : adj x y) : (∃ b, y = nbr x b) ∨ ∃ b, x = nbr y b := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp only [adj] at h
  have : (y1 = x1 + 1 ∧ y2 = x2) ∨ (y1 = x1 ∧ y2 = x2 + 1) ∨ (x1 = y1 + 1 ∧ x2 = y2) ∨ (x1 = y1 ∧ x2 = y2 + 1) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨true, by simp [nbr, a, b]⟩
  · exact .inl ⟨false, by simp [nbr, a, b]⟩
  · exact .inr ⟨true, by simp [nbr, a, b]⟩
  · exact .inr ⟨false, by simp [nbr, a, b]⟩

def set2 (w : Word) (x : Site) (a : Letter) (y : Site) (b : Letter) : Word := Function.update (Function.update w x a) y b
theorem ord_symm (a b a' b' : Letter) : ordMove a b a' b' = ordMove b a b' a' := by revert a b a' b'; decide
/-- one ordinary move on a bond, in either orientation -/
theorem mv {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (h : adj x y) {a b : Letter} (ho : ordMove (w x) (w y) a b = true) : Reach R 1 0 w (set2 w x a y b) := by
  have ne := adj_ne h
  rcases adj_nbr h with ⟨o, e⟩ | ⟨o, e⟩
  · refine ⟨[.move x o (w x) (w y) a b], ?_, le_rfl, by simp [pins, FreeEvent.isPin], ?_⟩
    · intro e' he'; rw [List.mem_singleton.1 he']; exact ⟨hx, e ▸ hy, ho⟩
    · simp only [go, FreeEvent.units, runUnits, Unit1.app, ← e, if_true, Option.bind_some, Function.update_of_ne ne.symm]; rfl
  · refine ⟨[.move y o (w y) (w x) b a], ?_, le_rfl, by simp [pins, FreeEvent.isPin], ?_⟩
    · intro e' he'; rw [List.mem_singleton.1 he']; exact ⟨hy, e ▸ hx, by rw [ord_symm]; exact ho⟩
    · simp only [go, FreeEvent.units, runUnits, Unit1.app, ← e, if_true, Option.bind_some, Function.update_of_ne ne]
      simp only [set2]; rw [Function.update_comm ne]
/-- one pin -/
theorem pn {x : Site} (hx : x ∈ R) {a : Letter} (h : pinMove (w x) a = true) : Reach R 1 1 w (Function.update w x a) := by
  refine ⟨[.pin x (w x) a], ?_, le_rfl, by simp [pins, FreeEvent.isPin], ?_⟩
  · intro e' he'; rw [List.mem_singleton.1 he']; exact ⟨hx, h⟩
  · simp [go, FreeEvent.units, runUnits, Unit1.app]

/-- exchange of the letters at two sites -/
def sw (w : Word) (x y : Site) : Word := fun z => w (Equiv.swap x y z)
theorem sw_eq {x y : Site} : sw w x y = set2 w x (w y) y (w x) := by
  funext z; unfold sw set2
  by_cases h1 : z = y
  · subst h1; simp
  · by_cases h2 : z = x
    · subst h2; rw [Function.update_of_ne h1]; simp
    · rw [Function.update_of_ne h1, Function.update_of_ne h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
theorem sw_l {x y : Site} : sw w x y x = w y := by simp [sw]
theorem sw_r {x y : Site} : sw w x y y = w x := by simp [sw]
theorem sw_o {x y z : Site} (h1 : z ≠ x) (h2 : z ≠ y) : sw w x y z = w z := by simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem sw_comm {x y : Site} : sw w x y = sw w y x := by unfold sw; rw [Equiv.swap_comm]
theorem sw_self {x : Site} : sw w x x = w := by funext z; simp [sw]
theorem sw_conj {x q y : Site} (h1 : x ≠ q) (h2 : x ≠ y) (h3 : q ≠ y) : sw (sw (sw w x q) q y) x q = sw w x y := by
  funext z; unfold sw
  congr 1
  by_cases a : z = x
  · subst a; rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm]
  · by_cases b : z = q
    · subst b; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm h3]
    · rw [Equiv.swap_apply_of_ne_of_ne a b]
      by_cases c : z = y
      · subst c; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne b c, Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne a c]
/-- sums over the region are unchanged -/
theorem sw_sum {M : Type*} [AddCommMonoid M] {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (f : Letter → M) : ∑ z ∈ R, f (sw w x y z) = ∑ z ∈ R, f (w z) := by
  refine Finset.sum_equiv (Equiv.swap x y) (fun z => ?_) fun z _ => rfl
  by_cases a : z = x
  · subst a; simp [hx, hy]
  · by_cases b : z = y
    · subst b; simp [hx, hy]
    · rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem bs (a : Letter) : a.single = !a.blank := by cases a <;> rfl
/-- **a blank exchanges with every neighbour** -/
theorem swB {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (h : adj x y) (hb : (w x).blank = true) : Reach R 2 0 w (sw w x y) := by
  have ne := adj_ne h
  rw [sw_eq]
  by_cases e : w x = w y
  · have : set2 w x (w y) y (w x) = w := by unfold set2; rw [← e, Function.update_eq_self, e, Function.update_eq_self]
    rw [this]; exact (Reach.refl w).mono (by omega) le_rfl
  · by_cases s : (w y).single = true
    · refine (mv hx hy h ?_).mono (by omega) le_rfl
      revert hb s; generalize w x = a; generalize w y = b; revert a b; decide
    · have h1 : ordMove (w x) (w y) .c .c = true := by revert hb s e; generalize w x = a; generalize w y = b; revert a b; decide
      have h2 := mv hx hy h h1
      have h3 : ordMove (set2 w x .c y .c x) (set2 w x .c y .c y) (w y) (w x) = true := by
        simp only [set2, Function.update_self, Function.update_of_ne ne]
        revert hb s e; generalize w x = a; generalize w y = b; revert a b; decide
      have h4 := h2.tr0 (mv hx hy h h3)
      convert h4 using 1
      funext z; unfold set2
      by_cases a : z = y
      · subst a; simp
      · by_cases b : z = x
        · subst b; simp [ne]
        · simp [a, b]
theorem swB' {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (h : adj x y) (hb : (w y).blank = true) : Reach R 2 0 w (sw w x y) := by
  rw [sw_comm]; exact swB hy hx (adj_comm h) hb

/-- four corners of a unit square in cyclic order -/
structure Cyc (R : Finset Site) (a b c d : Site) : Prop where
  ha : a ∈ R
  hb : b ∈ R
  hc : c ∈ R
  hd : d ∈ R
  ab : adj a b
  bc : adj b c
  cd : adj c d
  da : adj d a
  ac : a ≠ c
  bd : b ≠ d
theorem Cyc.rot {a b c d : Site} (h : Cyc R a b c d) : Cyc R b c d a := ⟨h.hb, h.hc, h.hd, h.ha, h.bc, h.cd, h.da, h.ab, h.bd, h.ac.symm⟩

/-- **two singles exchange if the other two corners are blank** -/
theorem swC {x q v u : Site} (h : Cyc R x q v u) (hv : (w v).blank = true) (hu : (w u).blank = true) : Reach R 10 0 w (sw w x q) := by
  have xq := adj_ne h.ab; have qv := adj_ne h.bc; have vu := adj_ne h.cd; have ux := adj_ne h.da; have xv := h.ac; have qu := h.bd
  -- the five exchanges
  have s1 := swB' (w := w) h.hb h.hc h.bc hv
  set w1 := sw w q v with e1
  have a1 : w1 x = w x ∧ w1 q = w v ∧ w1 v = w q ∧ w1 u = w u := ⟨sw_o xq xv, sw_l, sw_r, sw_o qu.symm vu.symm⟩
  have s2 := swB' (w := w1) h.ha h.hb h.ab (by rw [a1.2.1]; exact hv)
  set w2 := sw w1 x q with e2
  have a2 : w2 x = w v ∧ w2 q = w x ∧ w2 v = w q ∧ w2 u = w u := ⟨sw_l.trans a1.2.1, sw_r.trans a1.1, (sw_o xv.symm qv.symm).trans a1.2.2.1, (sw_o ux qu.symm).trans a1.2.2.2⟩
  have s3 := swB (w := w2) h.ha h.hd (adj_comm h.da) (by rw [a2.1]; exact hv)
  set w3 := sw w2 x u with e3
  have a3 : w3 x = w u ∧ w3 q = w x ∧ w3 v = w q ∧ w3 u = w v := ⟨sw_l.trans a2.2.2.2, (sw_o xq.symm qu).trans a2.2.1, (sw_o xv.symm vu).trans a2.2.2.1, sw_r.trans a2.1⟩
  have s4 := swB (w := w3) h.hd h.hc (adj_comm h.cd) (by rw [a3.2.2.2]; exact hv)
  set w4 := sw w3 u v with e4
  have a4 : w4 x = w u ∧ w4 q = w x ∧ w4 v = w v ∧ w4 u = w q := ⟨(sw_o ux.symm xv).trans a3.1, (sw_o qu qv).trans a3.2.1, sw_r.trans a3.2.2.2, sw_l.trans a3.2.2.1⟩
  have s5 := swB (w := w4) h.ha h.hd (adj_comm h.da) (by rw [a4.1]; exact hu)
  convert (((s1.tr0 s2).tr0 s3).tr0 s4).tr0 s5 using 1
  funext z
  by_cases zx : z = x
  · subst zx; rw [sw_l, sw_l, a4.2.2.2]
  by_cases zu : z = u
  · subst zu; rw [sw_r, a4.1, sw_o ux qu.symm]
  rw [sw_o (x := x) (y := u) zx zu]
  by_cases zq : z = q
  · subst zq; rw [sw_r, a4.2.1]
  by_cases zv : z = v
  · subst zv; rw [a4.2.2.1, sw_o xv.symm qv.symm]
  rw [sw_o zx zq, e4, sw_o zu zv, e3, sw_o zx zu, e2, sw_o zx zq, e1, sw_o zq zv]

/-! ## Rectangles -/
/-- a rectangle with sides `≥ 2`, `m + n ≤ D` -/
def Rect (R : Finset Site) (D : ℕ) : Prop := ∃ (a b : ℤ) (m n : ℕ), 2 ≤ m ∧ 2 ≤ n ∧ m + n ≤ D ∧ R = Finset.Ico a (a + m) ×ˢ Finset.Ico b (b + n)
def dst (x y : Site) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs
variable {D : ℕ}
theorem dst_le (h : Rect R D) {x y : Site} (hx : x ∈ R) (hy : y ∈ R) : dst x y ≤ D := by
  obtain ⟨a, b, m, n, h1, h2, h3, rfl⟩ := h
  simp only [Finset.mem_product, Finset.mem_Ico] at hx hy; unfold dst; omega
theorem next (h : Rect R D) {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y) : ∃ q ∈ R, adj x q ∧ dst q y + 1 = dst x y := by
  obtain ⟨a, b, m, n, h1, h2, h3, rfl⟩ := h
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp only [Finset.mem_product, Finset.mem_Ico, ne_eq, Prod.mk.injEq] at hx hy ne
  by_cases c1 : x1 < y1
  · exact ⟨(x1 + 1, x2), by simp only [Finset.mem_product, Finset.mem_Ico]; omega, by simp only [adj]; omega, by simp only [dst]; omega⟩
  by_cases c2 : y1 < x1
  · exact ⟨(x1 - 1, x2), by simp only [Finset.mem_product, Finset.mem_Ico]; omega, by simp only [adj]; omega, by simp only [dst]; omega⟩
  by_cases c3 : x2 < y2
  · exact ⟨(x1, x2 + 1), by simp only [Finset.mem_product, Finset.mem_Ico]; omega, by simp only [adj]; omega, by simp only [dst]; omega⟩
  · exact ⟨(x1, x2 - 1), by simp only [Finset.mem_product, Finset.mem_Ico]; omega, by simp only [adj]; omega, by simp only [dst]; omega⟩
theorem adj_cases {x q : Site} (a : adj x q) : q = (x.1 + 1, x.2) ∨ q = (x.1 - 1, x.2) ∨ q = (x.1, x.2 + 1) ∨ q = (x.1, x.2 - 1) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := q
  simp only [adj] at a; simp only [Prod.mk.injEq]; omega
theorem adj_mk {x1 x2 y1 y2 : ℤ} (h : (y1 = x1 ∧ (y2 = x2 + 1 ∨ x2 = y2 + 1)) ∨ (y2 = x2 ∧ (y1 = x1 + 1 ∨ x1 = y1 + 1))) : adj (x1, x2) (y1, y2) := by
  simp only [adj]; rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
theorem cyc_of (h : Rect R D) {x q : Site} (hx : x ∈ R) (hq : q ∈ R) (a : adj x q) : ∃ v u, Cyc R x q v u := by
  obtain ⟨a', b, m, n, h1, h2, h3, rfl⟩ := h
  obtain ⟨x1, x2⟩ := x
  have k := adj_cases a
  simp only at k
  have key : ∀ (y1 y2 v1 v2 u1 u2 : ℤ), q = (y1, y2) → (a' ≤ v1 ∧ v1 < a' + m) ∧ (b ≤ v2 ∧ v2 < b + n) → (a' ≤ u1 ∧ u1 < a' + m) ∧ (b ≤ u2 ∧ u2 < b + n) →
      ((v1 = y1 ∧ (v2 = y2 + 1 ∨ y2 = v2 + 1)) ∨ (v2 = y2 ∧ (v1 = y1 + 1 ∨ y1 = v1 + 1))) → ((u1 = v1 ∧ (u2 = v2 + 1 ∨ v2 = u2 + 1)) ∨ (u2 = v2 ∧ (u1 = v1 + 1 ∨ v1 = u1 + 1))) →
      ((x1 = u1 ∧ (x2 = u2 + 1 ∨ u2 = x2 + 1)) ∨ (x2 = u2 ∧ (x1 = u1 + 1 ∨ u1 = x1 + 1))) → ¬ (x1 = v1 ∧ x2 = v2) → ¬ (y1 = u1 ∧ y2 = u2) → ∃ v u, Cyc (Finset.Ico a' (a' + m) ×ˢ Finset.Ico b (b + n)) (x1, x2) q v u := by
    intro y1 y2 v1 v2 u1 u2 e c1 c2 d1 d2 d3 n1 n2
    subst e
    refine ⟨(v1, v2), (u1, u2), hx, hq, ?_, ?_, a, adj_mk d1, adj_mk d2, adj_mk d3, ?_, ?_⟩
    · simpa only [Finset.mem_product, Finset.mem_Ico] using c1
    · simpa only [Finset.mem_product, Finset.mem_Ico] using c2
    · simpa only [ne_eq, Prod.mk.injEq] using n1
    · simpa only [ne_eq, Prod.mk.injEq] using n2
  have hx' := hx; have hq' := hq
  simp only [Finset.mem_product, Finset.mem_Ico] at hx' hq'
  rcases k with k | k | k | k <;> rw [k] at hq' <;> simp only at hq'
  · by_cases c' : x2 + 1 < b + n
    · exact key _ _ (x1 + 1) (x2 + 1) x1 (x2 + 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key _ _ (x1 + 1) (x2 - 1) x1 (x2 - 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases c' : x2 + 1 < b + n
    · exact key _ _ (x1 - 1) (x2 + 1) x1 (x2 + 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key _ _ (x1 - 1) (x2 - 1) x1 (x2 - 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases c' : x1 + 1 < a' + m
    · exact key _ _ (x1 + 1) (x2 + 1) (x1 + 1) x2 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key _ _ (x1 - 1) (x2 + 1) (x1 - 1) x2 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases c' : x1 + 1 < a' + m
    · exact key _ _ (x1 + 1) (x2 - 1) (x1 + 1) x2 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key _ _ (x1 - 1) (x2 - 1) (x1 - 1) x2 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem has_nbr (h : Rect R D) {x : Site} (hx : x ∈ R) : ∃ q ∈ R, adj x q := by
  obtain ⟨a', b, m, n, h1, h2, h3, rfl⟩ := h
  obtain ⟨x1, x2⟩ := x
  simp only [Finset.mem_product, Finset.mem_Ico] at hx
  by_cases c' : x1 + 1 < a' + m
  · exact ⟨(x1 + 1, x2), by simp only [Finset.mem_product, Finset.mem_Ico]; omega, by simp only [adj]; omega⟩
  · exact ⟨(x1 - 1, x2), by simp only [Finset.mem_product, Finset.mem_Ico]; omega, by simp only [adj]; omega⟩

/-! ## Numbers of letters -/
/-- number of sites with letter `a` -/
def nl (R : Finset Site) (w : Word) (a : Letter) : ℕ := ∑ x ∈ R, if w x = a then 1 else 0
/-- number of singles -/
def ns (R : Finset Site) (w : Word) : ℕ := nl R w .c + nl R w .s
theorem nl_sw {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (a : Letter) : nl R (sw w x y) a = nl R w a := sw_sum hx hy fun b => if b = a then 1 else 0
theorem ns_sw {x y : Site} (hx : x ∈ R) (hy : y ∈ R) : ns R (sw w x y) = ns R w := by unfold ns; rw [nl_sw hx hy, nl_sw hx hy]
theorem nl_update {x : Site} (hx : x ∈ R) (a b : Letter) : nl R (Function.update w x a) b + (if w x = b then 1 else 0) = nl R w b + if a = b then 1 else 0 := by
  unfold nl
  rw [← Finset.add_sum_erase R _ hx, ← Finset.add_sum_erase R (fun z => if w z = b then 1 else 0) hx]
  have : ∑ z ∈ R.erase x, (if Function.update w x a z = b then 1 else 0) = ∑ z ∈ R.erase x, if w z = b then 1 else 0 :=
    Finset.sum_congr rfl fun z hz => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  rw [this, Function.update_self]; omega
theorem nl_pos {a : Letter} (h : 0 < nl R w a) : ∃ x ∈ R, w x = a := by
  by_contra c; push_neg at c
  rw [nl, Finset.sum_eq_zero fun x hx => if_neg (c x hx)] at h; omega
theorem nl_two {a : Letter} (h : 1 < nl R w a) : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ w x = a ∧ w y = a := by
  have : nl R w a = (R.filter fun x => w x = a).card := (Finset.card_filter _ _).symm
  rw [this] at h
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.1 h
  exact ⟨x, (Finset.mem_filter.1 hx).1, y, (Finset.mem_filter.1 hy).1, ne, (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2⟩
theorem nl_sum : nl R w .e + nl R w .d + nl R w .c + nl R w .s = R.card := by
  unfold nl; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun x _ => by cases w x <;> rfl
theorem count_eq : count R w = 2 * nl R w .d + nl R w .c + nl R w .s := by
  unfold count nl; push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by cases w x <;> rfl
theorem parity_eq : parity R w = (nl R w .s : ZMod 2) := by
  unfold parity nl; push_cast
  exact Finset.sum_congr rfl fun x _ => by cases w x <;> rfl
/-- moves keep count and parity, and nothing changes outside `R` -/
theorem go_inv : ∀ (l : List FreeEvent) (w w' : Word), (∀ e ∈ l, e.ok R) → pins l = 0 → go l w = some w' → count R w' = count R w ∧ parity R w' = parity R w
  | [], w, w', _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | e :: l, w, w', h1, h2, h => by
    simp only [go] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    have h3 : e.isPin = false ∧ pins l = 0 := by
      unfold pins at *; rw [List.countP_cons] at h2
      cases c : e.isPin <;> simp [c] at h2 ⊢; exact h2
    obtain ⟨a, b⟩ := go_inv l v w' (fun e' he' => h1 e' (List.mem_cons_of_mem _ he')) h3.2 h
    have ok := h1 e List.mem_cons_self
    have u := free_units e ok
    have c := runUnits_count e.units w v hv u.2.2.1
    cases e with
    | pin => simp [FreeEvent.isPin] at h3
    | move x o a₁ b₁ a₂ b₂ =>
      have e1 : unitsDn (FreeEvent.move x o a₁ b₁ a₂ b₂).units = 0 := u.1
      have e2 := u.2.1
      exact ⟨by rw [a, c.1, e1, add_zero], by rw [b, c.2, e2, add_zero]⟩
theorem go_out : ∀ (l : List FreeEvent) (w w' : Word), (∀ e ∈ l, e.ok R) → go l w = some w' → ∀ x ∉ R, w' x = w x
  | [], w, w', _, h => by cases h; exact fun _ _ => rfl
  | e :: l, w, w', h1, h => fun x hx => by
    simp only [go] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    rw [go_out l v w' (fun e' he' => h1 e' (List.mem_cons_of_mem _ he')) h x hx]
    have ok := h1 e List.mem_cons_self
    have ap : ∀ (u : Unit1) (w v : Word), u.x ∈ R → u.app w = some v → v x = w x := fun u w v hu h => by
      unfold Unit1.app at h; split at h
      · cases h; rw [Function.update_of_ne]; rintro rfl; exact hx hu
      · cases h
    cases e with
    | pin y a a' =>
      simp only [FreeEvent.units, runUnits] at hv
      obtain ⟨v1, h2, h3⟩ := Option.bind_eq_some_iff.1 hv
      cases h3; exact ap _ _ _ ok.1 h2
    | move y o a b a' b' =>
      simp only [FreeEvent.units, runUnits] at hv
      obtain ⟨v1, h2, h3⟩ := Option.bind_eq_some_iff.1 hv
      obtain ⟨v2, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
      cases h5; rw [ap _ _ _ ok.2.1 h4, ap _ _ _ ok.1 h2]
theorem Reach.inv (h : Reach R k 0 w w') : count R w' = count R w ∧ parity R w' = parity R w := by
  obtain ⟨l, a, -, c, d⟩ := h; exact go_inv l w w' a (by omega) d
/-- parity is kept by pins too -/
theorem go_par : ∀ (l : List FreeEvent) (w w' : Word), (∀ e ∈ l, e.ok R) → go l w = some w' → parity R w' = parity R w
  | [], w, w', _, h => by cases h; rfl
  | e :: l, w, w', h1, h => by
    simp only [go] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    have u := free_units e (h1 e List.mem_cons_self)
    rw [go_par l v w' (fun e' he' => h1 e' (List.mem_cons_of_mem _ he')) h, (runUnits_count e.units w v hv u.2.2.1).2, u.2.1, add_zero]
theorem Reach.par (h : Reach R k p w w') : parity R w' = parity R w := by obtain ⟨l, a, -, -, d⟩ := h; exact go_par l w w' a d
theorem Reach.out (h : Reach R k p w w') {x : Site} (hx : x ∉ R) : w' x = w x := by obtain ⟨l, a, -, -, d⟩ := h; exact go_out l w w' a d x hx

/-! ## Every event is reversible -/
def rv : FreeEvent → FreeEvent | .move x h a b a' b' => .move x h a' b' a b | .pin x a a' => .pin x a' a
theorem ord_rev (a b a' b' : Letter) : ordMove a b a' b' = ordMove a' b' a b := by revert a b a' b'; decide
theorem pin_rev (a a' : Letter) : pinMove a a' = pinMove a' a := by revert a a'; decide
theorem nbr_ne (x : Site) (h : Bool) : nbr x h ≠ x := by obtain ⟨a, b⟩ := x; cases h <;> simp [nbr]
theorem Reach.symm (h : Reach R k p w w') : Reach R k p w' w := by
  obtain ⟨l, a, b, c, d⟩ := h
  refine ⟨(l.map rv).reverse, ?_, by simpa using b, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
    have := a e' he'
    cases e' with
    | move => exact ⟨this.1, this.2.1, by rw [← ord_rev]; exact this.2.2⟩
    | pin => exact ⟨this.1, by rw [← pin_rev]; exact this.2⟩
  · unfold pins at *; rw [List.countP_reverse, List.countP_map]
    refine le_trans (le_of_eq (List.countP_congr fun e _ => ?_)) c
    cases e <;> simp [rv, FreeEvent.isPin]
  · clear a b c
    induction l generalizing w with
    | nil => cases d; rfl
    | cons e l ih =>
      simp only [go] at d
      obtain ⟨v, hv, d⟩ := Option.bind_eq_some_iff.1 d
      rw [List.map_cons, List.reverse_cons, go_append, ih d]
      cases e with
      | pin x a a' =>
        simp only [FreeEvent.units, runUnits, Unit1.app] at hv
        split at hv
        · next h => simp at hv; subst hv; simp [go, rv, FreeEvent.units, runUnits, Unit1.app, ← h]
        · simp at hv
      | move x o a b a' b' =>
        have ne := nbr_ne x o
        simp only [FreeEvent.units, runUnits, Unit1.app] at hv
        split at hv
        · next h =>
          simp only [Option.bind_some, Function.update_of_ne ne] at hv
          split at hv
          · next h' =>
            simp at hv; subst hv
            simp only [go, rv, FreeEvent.units, runUnits, Unit1.app, Option.bind_some, Function.update_self, Function.update_of_ne ne.symm, Function.update_of_ne ne, if_true]
            congr 1; funext z
            by_cases z1 : z = nbr x o
            · subst z1; simp [h']
            · by_cases z2 : z = x
              · subst z2; rw [Function.update_of_ne z1, Function.update_self, h]
              · rw [Function.update_of_ne z1, Function.update_of_ne z2, Function.update_of_ne z1, Function.update_of_ne z2]
          · simp at hv
        · simp at hv
end FH.R7
