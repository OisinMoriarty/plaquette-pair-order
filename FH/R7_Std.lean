/-
FH.R7_Std: words, part 2: exchange at any distance, removal of two equal singles, standardisation (`clean`: Lemma D.2), a letter at a given site (`prep`, `prepP`), the final permutation (`fin`, `finP`).
All bounds are explicit; `D` = sum of the two sides. With pins (`…P`) no condition on the count is needed: this is the word part of Lemma B.12. No axioms, no `sorry`.
-/
import FH.R7_Word
noncomputable section
namespace FH.R7
open FH FH.Fin
local instance : Fintype Letter := ⟨{.e, .d, .c, .s}, fun x => by cases x <;> decide⟩
variable {R : Finset Site} {D : ℕ} {w : Word}

theorem ns_eq : ns R w = (R.filter fun x => (w x).single = true).card := by
  rw [Finset.card_filter]; unfold ns nl; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by cases w x <;> rfl
theorem ns_le : ns R w ≤ R.card := by rw [ns_eq]; exact Finset.card_filter_le _ _
theorem ns_three {x y z : Site} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (a : x ≠ y) (b : y ≠ z) (c : x ≠ z) (h1 : (w x).single = true) (h2 : (w y).single = true) (h3 : (w z).single = true) :
    3 ≤ ns R w := by
  rw [ns_eq]
  have : ({x, y, z} : Finset Site) ⊆ R.filter fun x => (w x).single = true := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [*]
  refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
  rw [Finset.card_insert_of_notMem (by simp [a, c]), Finset.card_insert_of_notMem (by simp [b]), Finset.card_singleton]
theorem blank_of (h : ns R w < R.card) : ∃ x ∈ R, (w x).blank = true := by
  by_contra c; push_neg at c
  have : R.filter (fun x => (w x).single = true) = R := Finset.filter_true_of_mem fun x hx => by have := c x hx; rw [bs]; simpa using this
  rw [ns_eq, this] at h; omega
theorem nb {a : Letter} (h : ¬ a.single = true) : a.blank = true := by cases a <;> simp_all [Letter.single, Letter.blank]
theorem bn {a : Letter} (h : ¬ a.blank = true) : a.single = true := by cases a <;> simp_all [Letter.single, Letter.blank]

/-- adjacent exchange with at most two singles -/
theorem swA (h : Rect R D) {x q : Site} (hx : x ∈ R) (hq : q ∈ R) (a : adj x q) (hs : ns R w ≤ 2) : Reach R 10 0 w (sw w x q) := by
  by_cases b1 : (w x).blank = true
  · exact (swB hx hq a b1).mono (by omega) le_rfl
  by_cases b2 : (w q).blank = true
  · exact (swB' hx hq a b2).mono (by omega) le_rfl
  obtain ⟨v, u, c⟩ := cyc_of h hx hq a
  refine swC c ?_ ?_ <;> by_contra k
  · have := ns_three hx hq c.hc (adj_ne a) (adj_ne c.bc) c.ac (bn b1) (bn b2) (bn k); omega
  · have := ns_three hx hq c.hd (adj_ne a) c.bd (adj_ne c.da).symm (bn b1) (bn b2) (bn k); omega
/-- **exchange of the letters at two arbitrary sites**, all other letters restored, with at most two singles -/
theorem swT (h : Rect R D) : ∀ (n : ℕ) (w : Word) (x y : Site), x ∈ R → y ∈ R → dst x y ≤ n → ns R w ≤ 2 → Reach R (20 * n) 0 w (sw w x y)
  | 0, w, x, y, _, _, d, _ => by
    have : x = y := by unfold dst at d; ext <;> omega
    subst this; rw [sw_self]; exact (Reach.refl w).mono (by omega) le_rfl
  | n + 1, w, x, y, hx, hy, d, hs => by
    by_cases e : x = y
    · subst e; rw [sw_self]; exact (Reach.refl w).mono (by omega) le_rfl
    obtain ⟨q, hq, a, dq⟩ := next h hx hy e
    have s1 := swA h hx hq a hs
    by_cases e' : q = y
    · subst e'; exact s1.mono (by omega) le_rfl
    have s2 := swT h n (sw w x q) q y hq hy (by omega) (by rw [ns_sw hx hq]; exact hs)
    have s3 := swA (w := sw (sw w x q) q y) h hx hq a (by rw [ns_sw hq hy, ns_sw hx hq]; exact hs)
    rw [sw_conj (adj_ne a) e e'] at s3
    exact ((s1.tr0 s2).tr0 s3).mono (by omega) le_rfl
theorem swD (h : Rect R D) {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (hs : ns R w ≤ 2) : Reach R (20 * D) 0 w (sw w x y) := swT h D w x y hx hy (dst_le h hx hy) hs

/-! ## Two singles less -/
/-- the aim: two singles fewer within `k` moves, and a blank -/
def Less (R : Finset Site) (k : ℕ) (w : Word) : Prop := ∃ w', Reach R k 0 w w' ∧ ns R w' + 2 = ns R w ∧ ∃ x ∈ R, (w' x).blank = true
theorem Less.of {k k' : ℕ} {w v : Word} (h : Reach R k 0 w v) (e : ns R v = ns R w) (l : Less R k' v) : Less R (k + k') w := by
  obtain ⟨w', a, b, c⟩ := l; exact ⟨w', h.tr0 a, by rw [b, e], c⟩
theorem Less.mono {k k' : ℕ} {w : Word} (h : Less R k w) (l : k ≤ k') : Less R k' w := by obtain ⟨w', a, b⟩ := h; exact ⟨w', a.mono l le_rfl, b⟩
theorem nl_set2 {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y) (a b l : Letter) :
    nl R (set2 w x a y b) l + (if w x = l then 1 else 0) + (if w y = l then 1 else 0) = nl R w l + (if a = l then 1 else 0) + (if b = l then 1 else 0) := by
  have h1 := nl_update (w := w) hx a l
  have h2 := nl_update (w := Function.update w x a) hy b l
  rw [Function.update_of_ne ne.symm] at h2
  unfold set2; omega
theorem conv {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (a : adj x y) (e : w x = w y) (s : (w x).single = true) : Less R 1 w := by
  have ne := adj_ne a
  refine ⟨set2 w x .e y .d, mv hx hy a ?_, ?_, x, hx, by simp [set2, ne, Letter.blank]⟩
  · rw [← e]; revert s; generalize w x = l; revert l; decide
  · have h1 := nl_set2 (w := w) hx hy ne .e .d .c
    have h2 := nl_set2 (w := w) hx hy ne .e .d .s
    rw [← e] at h1 h2
    unfold ns
    generalize w x = l at *
    cases l <;> simp [Letter.single] at s h1 h2 ⊢ <;> omega
theorem two_of {a b c : Letter} (h1 : a.single = true) (h2 : b.single = true) (h3 : c.single = true) (n1 : a ≠ b) (n2 : b ≠ c) : a = c := by revert a b c; decide
theorem blkL {a b c d : Site} (h : Cyc R a b c d) (ha : (w a).blank = true) (hb : (w b).single = true) (hc : (w c).single = true) (hd : (w d).single = true) : Less R 3 w := by
  by_cases e1 : w b = w c
  · exact (conv h.hb h.hc h.bc e1 hb).mono (by omega)
  by_cases e2 : w c = w d
  · exact (conv h.hc h.hd h.cd e2 hc).mono (by omega)
  have e3 := two_of hb hc hd e1 e2
  have s := swB h.ha h.hb h.ab ha
  have d1 : sw w a b d = w d := sw_o (adj_ne h.da) h.bd.symm
  exact Less.of s (ns_sw h.ha h.hb) (conv (w := sw w a b) h.hd h.ha h.da (by rw [d1, sw_l, e3]) (by rw [d1]; exact hd))
/-- a block with three singles, and a blank somewhere -/
theorem blk (h : Rect R D) {a b c d : Site} (hc : Cyc R a b c d) : ∀ (n : ℕ) (w : Word) (p : Site), p ∈ R → (w p).blank = true → dst p a ≤ n →
    (w b).single = true → (w c).single = true → (w d).single = true → Less R (2 * n + 3) w
  | 0, w, p, hp, bp, dn, sb, sc, sd => by
    have : p = a := by unfold dst at dn; ext <;> omega
    subst this; exact blkL hc bp sb sc sd
  | n + 1, w, p, hp, bp, dn, sb, sc, sd => by
    by_cases ba : (w a).blank = true
    · exact (blkL hc ba sb sc sd).mono (by omega)
    have cr : ∀ {x : Site}, (w x).single = true → p ≠ x := fun {x} s e => by rw [e] at bp; rw [bs, bp] at s; cases s
    obtain ⟨q, hq, a', dq⟩ := next h hp hc.ha (cr (bn ba))
    have s := swB hp hq a' bp
    have ez := ns_sw (w := w) hp hq
    have eq : sw w p q q = w p := sw_r
    have eo : ∀ {x : Site}, (w x).single = true → x ≠ q → (sw w p q x).single = true := fun {x} s' n' => by rw [sw_o (cr s').symm n']; exact s'
    by_cases q1 : q = a
    · subst q1
      exact (Less.of s ez (blkL hc (by rw [eq]; exact bp) (eo sb (adj_ne hc.ab).symm) (eo sc hc.ac.symm) (eo sd (adj_ne hc.da)))).mono (by omega)
    by_cases q2 : q = b
    · subst q2
      exact (Less.of s ez (blkL hc.rot (by rw [eq]; exact bp) (eo sc (adj_ne hc.bc).symm) (eo sd hc.bd.symm) (eo (bn ba) (adj_ne hc.ab)))).mono (by omega)
    by_cases q3 : q = c
    · subst q3
      exact (Less.of s ez (blkL hc.rot.rot (by rw [eq]; exact bp) (eo sd (adj_ne hc.cd).symm) (eo (bn ba) hc.ac) (eo sb (adj_ne hc.bc)))).mono (by omega)
    by_cases q4 : q = d
    · subst q4
      exact (Less.of s ez (blkL hc.rot.rot.rot (by rw [eq]; exact bp) (eo (bn ba) (adj_ne hc.da).symm) (eo sb hc.bd) (eo sc (adj_ne hc.cd)))).mono (by omega)
    exact (Less.of s ez (blk h hc n _ q hq (by rw [eq]; exact bp) (by omega) (eo sb (Ne.symm q2)) (eo sc (Ne.symm q3)) (eo sd (Ne.symm q4)))).mono (by omega)
/-- **two equal singles and a blank: two singles fewer in `O(D)` moves** -/
theorem red (h : Rect R D) : ∀ (n : ℕ) (w : Word) (x y : Site), x ∈ R → y ∈ R → x ≠ y → dst x y ≤ n → w x = w y → (w x).single = true → (∃ p ∈ R, (w p).blank = true) →
    Less R (10 * n + (2 * D + 3)) w
  | 0, w, x, y, _, _, ne, dn, _, _, _ => absurd (show x = y by unfold dst at dn; ext <;> omega) ne
  | n + 1, w, x, y, hx, hy, ne, dn, e, s, ⟨p, hp, bp⟩ => by
    obtain ⟨q, hq, a, dq⟩ := next h hx hy ne
    by_cases qy : q = y
    · subst qy; exact (conv hx hy a e s).mono (by omega)
    have xq := adj_ne a
    have rec' : Reach R 10 0 w (sw w x q) → (∃ p ∈ R, (sw w x q p).blank = true) → Less R (10 * (n + 1) + (2 * D + 3)) w := fun r b => by
      have : sw w x q y = w y := sw_o ne.symm (Ne.symm qy)
      exact (Less.of r (ns_sw hx hq) (red h n _ q y hq hy qy (by omega) (by rw [sw_r, this, e]) (by rw [sw_r]; exact s) b)).mono (by omega)
    by_cases bq : (w q).blank = true
    · exact rec' ((swB' hx hq a bq).mono (by omega) le_rfl) ⟨x, hx, by rw [sw_l]; exact bq⟩
    by_cases eq : w q = w x
    · exact (red h n w q y hq hy qy (by omega) (by rw [eq, e]) (by rw [eq]; exact s) ⟨p, hp, bp⟩).mono (by omega)
    obtain ⟨v, u, c⟩ := cyc_of h hx hq a
    by_cases sv : (w v).single = true
    · exact (blk h c.rot.rot.rot D w p hp bp (dst_le h hp c.hd) s (bn bq) sv).mono (by omega)
    by_cases su : (w u).single = true
    · exact (blk h c.rot.rot D w p hp bp (dst_le h hp c.hc) su s (bn bq)).mono (by omega)
    refine rec' (swC c (nb sv) (nb su)) ⟨v, c.hc, ?_⟩
    rw [sw_o c.ac.symm (adj_ne c.bc).symm]; exact nb sv

/-- **the canonical state**: at most one `c`, at most one `s` -/
def Red (R : Finset Site) (w : Word) : Prop := nl R w .c ≤ 1 ∧ nl R w .s ≤ 1
theorem Red.ns {w : Word} (h : Red R w) : ns R w ≤ 2 := by unfold R7.ns; have := h.1; have := h.2; omega
/-- **standardisation** (Lemma D.2) -/
theorem clean (h : Rect R D) : ∀ (n : ℕ) (w : Word), ns R w ≤ n → (∃ p ∈ R, (w p).blank = true) → ∃ w', Reach R (n * (12 * D + 3)) 0 w w' ∧ Red R w'
  | n, w, hn, hb => by
    by_cases r : Red R w
    · exact ⟨w, (Reach.refl w).mono (by omega) le_rfl, r⟩
    have : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ w x = w y ∧ (w x).single = true := by
      unfold Red at r
      by_cases c : 1 < nl R w .c
      · obtain ⟨x, hx, y, hy, ne, a, b⟩ := nl_two c; exact ⟨x, hx, y, hy, ne, by rw [a, b], by rw [a]; rfl⟩
      · obtain ⟨x, hx, y, hy, ne, a, b⟩ := nl_two (a := .s) (w := w) (R := R) (by omega); exact ⟨x, hx, y, hy, ne, by rw [a, b], by rw [a]; rfl⟩
    obtain ⟨x, hx, y, hy, ne, e, s⟩ := this
    obtain ⟨v, a, b, c⟩ := red h D w x y hx hy ne (dst_le h hx hy) e s hb
    match n, hn with
    | 0, hn => omega
    | n + 1, hn =>
      obtain ⟨w', a', r'⟩ := clean h n v (by omega) c
      exact ⟨w', (a.tr0 a').mono (by have := Nat.succ_mul n (12 * D + 3); simp only [Nat.succ_eq_add_one] at this; omega) le_rfl, r'⟩

/-! ## A letter at a site -/
theorem ns_upd {x : Site} (hx : x ∈ R) (a : Letter) : ns R (Function.update w x a) ≤ ns R w + 1 := by
  have h1 := nl_update (w := w) hx a .c
  have h2 := nl_update (w := w) hx a .s
  unfold ns; cases a <;> simp at h1 h2 <;> omega
/-- both blanks are present -/
theorem avail (h : Red R w) (h1 : 2 < count R w) (h2 : count R w + 2 < 2 * R.card) : 0 < nl R w .e ∧ 0 < nl R w .d := by
  have a := count_eq (R := R) (w := w); have b := nl_sum (R := R) (w := w); have c := h.1; have d := h.2
  constructor <;> omega
theorem pairs {x y : Site} (hx : x ∈ R) (hy : y ∈ R) (a : adj x y) (h1 : w x = .e) (h2 : w y = .d) {l : Letter} (hl : l.single = true) :
    Reach R 1 0 w (set2 w x l y l) ∧ ns R (set2 w x l y l) ≤ ns R w + 2 := by
  refine ⟨mv hx hy a ?_, ?_⟩
  · rw [h1, h2]; revert l; decide
  · have k1 := nl_set2 (w := w) hx hy (adj_ne a) l l .c
    have k2 := nl_set2 (w := w) hx hy (adj_ne a) l l .s
    unfold ns; cases l <;> simp [Letter.single] at hl k1 k2 ⊢ <;> omega
/-- **any letter can be brought to any site** (Lemma D.3, "bring `a_i` to its site") -/
theorem prep (h : Rect R D) (r : Red R w) (h1 : 2 < count R w) (h2 : count R w + 2 < 2 * R.card) {z : Site} (hz : z ∈ R) (a : Letter) :
    ∃ w', Reach R (40 * D + 1) 0 w w' ∧ w' z = a ∧ ns R w' ≤ 4 := by
  obtain ⟨pe, pd⟩ := avail r h1 h2
  have ex : ∀ l, 0 < nl R w l → ∃ w', Reach R (20 * D) 0 w w' ∧ w' z = l ∧ (∀ k, nl R w' k = nl R w k) := fun l hl => by
    obtain ⟨y, hy, e⟩ := nl_pos hl
    exact ⟨_, swD h hz hy r.ns, by rw [sw_l, e], fun k => nl_sw hz hy k⟩
  have fin : ∀ l, 0 < nl R w l → ∃ w', Reach R (40 * D + 1) 0 w w' ∧ w' z = l ∧ ns R w' ≤ 4 := fun l hl => by
    obtain ⟨w', x, y, k⟩ := ex l hl
    exact ⟨w', x.mono (by omega) le_rfl, y, by have := r.ns; unfold ns at *; rw [k, k]; omega⟩
  have sg : a.single = true → ∃ w', Reach R (40 * D + 1) 0 w w' ∧ w' z = a ∧ ns R w' ≤ 4 := fun ha => by
    obtain ⟨w1, a1, a2, a3⟩ := ex .e pe
    have n1 : ns R w1 ≤ 2 := by have := r.ns; unfold ns at *; rw [a3, a3]; exact this
    obtain ⟨y, hy, ey⟩ := nl_pos (w := w1) (a := .d) (R := R) (by rw [a3]; exact pd)
    obtain ⟨q, hq, aq⟩ := has_nbr h hz
    have s := swD (w := w1) h hq hy n1
    have zq := adj_ne aq
    have zy : z ≠ y := by rintro rfl; rw [a2] at ey; cases ey
    have p := pairs (w := sw w1 q y) hz hq aq (by rw [sw_o zq zy, a2]) (by rw [sw_l, ey]) ha
    exact ⟨_, ((a1.tr0 s).tr0 p.1).mono (by omega) le_rfl, by simp [set2, zq], p.2.trans (by rw [ns_sw hq hy]; omega)⟩
  cases a
  · exact fin _ pe
  · exact fin _ pd
  · exact sg rfl
  · exact sg rfl
/-- letters without swap parity are changed into each other by two pins -/
theorem pinTo {x : Site} (hx : x ∈ R) {a : Letter} (h1 : w x ≠ .s) (h2 : a ≠ .s) : Reach R 2 2 w (Function.update w x a) := by
  have one : ∀ {w : Word} {a}, pinMove (w x) a = true → Reach R 2 2 w (Function.update w x a) := fun {w a} h => (pn hx h).mono (by omega) (by omega)
  have two : ∀ {a b}, pinMove (w x) b = true → pinMove b a = true → Reach R 2 2 w (Function.update w x a) := fun {a b} k1 k2 => by
    have := (pn hx k1).trans (pn (w := Function.update w x b) (a := a) hx (by rw [Function.update_self]; exact k2))
    rwa [Function.update_idem] at this
  have id' : w x = a → Reach R 2 2 w (Function.update w x a) := fun e => by rw [← e, Function.update_eq_self]; exact (Reach.refl w).mono (by omega) (by omega)
  cases e : w x <;> cases a <;> first
    | exact absurd e h1
    | exact absurd rfl h2
    | exact id' e
    | exact one (by rw [e]; rfl)
    | exact two (b := .c) (by rw [e]; rfl) rfl
/-- the same with at most 4 pins and no condition on the count -/
theorem prepP (h : Rect R D) (r : Red R w) (hM : 6 ≤ R.card) {z : Site} (hz : z ∈ R) (a : Letter) :
    ∃ w', Reach R (40 * D + 5) 4 w w' ∧ w' z = a ∧ ns R w' ≤ 4 := by
  have n0 := r.ns
  by_cases ha : a = .s
  · subst ha
    by_cases e : 0 < nl R w .s
    · obtain ⟨y, hy, e⟩ := nl_pos e
      exact ⟨_, (swD h hz hy n0).mono (by omega) (by omega), by rw [sw_l, e], by rw [ns_sw hz hy]; omega⟩
    · have ne : ∀ x ∈ R, w x ≠ .s := fun x hx k => e (by unfold nl; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hx, by simp [k]⟩)
      obtain ⟨q, hq, aq⟩ := has_nbr h hz
      have zq := adj_ne aq
      have s1 := pinTo (w := w) hz (ne z hz) (a := .e) (by decide)
      have s2 := pinTo (w := Function.update w z .e) hq (by rw [Function.update_of_ne zq.symm]; exact ne q hq) (a := .d) (by decide)
      have p := pairs (w := Function.update (Function.update w z .e) q .d) hz hq aq (by simp [zq]) (by simp) (l := .s) rfl
      refine ⟨_, ((s1.trans s2).trans p.1).mono (by omega) (by omega), by simp [set2, zq], ?_⟩
      have k1 := nl_set2 (w := Function.update (Function.update w z .e) q .d) hz hq zq .s .s .c
      have k2 := nl_set2 (w := Function.update (Function.update w z .e) q .d) hz hq zq .s .s .s
      have k3 := nl_set2 (w := w) hz hq zq .e .d .c
      have k4 := nl_set2 (w := w) hz hq zq .e .d .s
      have e1 : Function.update (Function.update w z .e) q .d z = .e := by simp [zq]
      have e2 : Function.update (Function.update w z .e) q .d q = .d := by simp
      rw [e1, e2] at k1 k2
      unfold set2 at k3 k4
      simp at k1 k2 k3 k4
      unfold ns at *; omega
  · have go' : ∀ v : Word, ns R v ≤ 2 → v z ≠ .s → Reach R 2 2 v (Function.update v z a) ∧ ns R (Function.update v z a) ≤ 4 := fun v n k =>
      ⟨pinTo hz k ha, (ns_upd hz a).trans (by omega)⟩
    by_cases e : w z = .s
    · obtain ⟨y, hy, b⟩ := blank_of (R := R) (w := w) (by omega)
      have := go' (sw w z y) (by rw [ns_sw hz hy]; exact n0) (by rw [sw_l]; intro k; rw [k] at b; cases b)
      exact ⟨_, ((swD h hz hy n0).trans this.1).mono (by omega) (by omega), by simp, this.2⟩
    · have := go' w n0 e
      exact ⟨_, this.1.mono (by omega) (by omega), by simp, this.2⟩

/-! ## The last permutation -/
theorem perm (h : Rect R D) (B : Word) : ∀ (n : ℕ) (A : Word), ns R A ≤ 2 → (∀ a, nl R A a = nl R B a) → (∀ x ∉ R, A x = B x) → (R.filter fun x => A x ≠ B x).card ≤ n →
    Reach R (n * (20 * D)) 0 A B
  | n, A, hs, hl, ho, hn => by
    by_cases e : ∃ x ∈ R, A x ≠ B x
    swap
    · push_neg at e
      have : A = B := funext fun x => by by_cases hx : x ∈ R; exacts [e x hx, ho x hx]
      subst this; exact (Reach.refl A).mono (by omega) le_rfl
    obtain ⟨x, hx, ne⟩ := e
    -- a wrong site with the letter wanted at `x`
    have : ∃ y ∈ R, A y = B x ∧ B y ≠ B x := by
      by_contra c; push_neg at c
      have k := hl (B x)
      have : ∑ y ∈ R, (if A y = B x then 1 else 0) < ∑ y ∈ R, if B y = B x then 1 else 0 := by
        refine Finset.sum_lt_sum (fun y hy => ?_) ⟨x, hx, by simp [ne]⟩
        by_cases k' : A y = B x
        · simp [k', c y hy k']
        · simp [k']
      exact absurd k this.ne
    obtain ⟨y, hy, e1, e2⟩ := this
    have s := swD (w := A) h hx hy hs
    have xy : x ≠ y := by rintro rfl; exact ne e1
    have lt : (R.filter fun z => sw A x y z ≠ B z).card < (R.filter fun z => A z ≠ B z).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun k => ?_⟩)
      · obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨z1, ?_⟩
        by_cases a : z = x
        · subst a; exact ne
        by_cases b : z = y
        · subst b; rw [e1]; exact e2.symm
        · rwa [sw_o a b] at z2
      · have : x ∈ R.filter fun z => sw A x y z ≠ B z := by rw [k]; exact Finset.mem_filter.2 ⟨hx, ne⟩
        exact (Finset.mem_filter.1 this).2 (by rw [sw_l, e1])
    match n, hn with
    | 0, hn => omega
    | n + 1, hn =>
      have r := perm h B n (sw A x y) (by rw [ns_sw hx hy]; exact hs) (fun a => by rw [nl_sw hx hy]; exact hl a)
        (fun z hz => by rw [sw_o (by rintro rfl; exact hz hx) (by rintro rfl; exact hz hy)]; exact ho z hz) (by omega)
      exact (s.tr0 r).mono (by have := Nat.succ_mul n (20 * D); simp only [Nat.succ_eq_add_one] at this; omega) le_rfl
theorem par1 {a b : ℕ} (h : (a : ZMod 2) = b) (h1 : a ≤ 1) (h2 : b ≤ 1) : a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | (exfalso; revert h; decide)
/-- two canonical words with the same count and parity -/
theorem fin (h : Rect R D) {A B : Word} (hA : Red R A) (hB : Red R B) (hn : count R A = count R B) (hp : parity R A = parity R B) (ho : ∀ x ∉ R, A x = B x) :
    Reach R (R.card * (20 * D)) 0 A B := by
  refine perm h B _ A hA.ns ?_ ho (Finset.card_filter_le _ _)
  have s := par1 (by rw [← parity_eq, ← parity_eq]; exact hp) hA.2 hB.2
  have a1 := count_eq (R := R) (w := A); have a2 := count_eq (R := R) (w := B)
  have b1 := nl_sum (R := R) (w := A); have b2 := nl_sum (R := R) (w := B)
  have c1 := hA.1; have c2 := hB.1
  intro a; cases a <;> omega
/-- every letter without parity becomes `e` -/
theorem flat (A : Word) : ∀ T : Finset Site, T ⊆ R → Reach R (2 * T.card) (2 * T.card) A fun x => if x ∈ T ∧ A x ≠ .s then .e else A x := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simpa using Reach.refl (R := R) A
  | insert x T hx ih =>
    intro hT
    have i := ih fun y hy => hT (Finset.mem_insert_of_mem hy)
    rw [Finset.card_insert_of_notMem hx]
    by_cases s : A x = .s
    · refine (i.mono (k' := 2 * (T.card + 1)) (p' := 2 * (T.card + 1)) (by omega) (by omega)).trans (Reach.refl _) |>.mono le_rfl le_rfl |> fun k => ?_
      convert k using 1
      funext y; by_cases e : y = x
      · subst e; simp [s]
      · simp [e]
    · have := i.trans (pinTo (w := fun y => if y ∈ T ∧ A y ≠ .s then .e else A y) (hT (Finset.mem_insert_self _ _)) (a := .e) (by simp [hx, s]) (by decide))
      refine (?_ : Reach R _ _ A _).mono (show 2 * T.card + 2 ≤ _ by omega) (show 2 * T.card + 2 ≤ _ by omega)
      convert this using 1
      funext y; by_cases e : y = x
      · subst e; simp [s]
      · simp [e]
/-- with pins only the parity must agree -/
theorem finP (h : Rect R D) {A B : Word} (hA : Red R A) (hB : Red R B) (hp : parity R A = parity R B) (ho : ∀ x ∉ R, A x = B x) :
    Reach R (R.card * (20 * D) + 4 * R.card) (4 * R.card) A B := by
  have s := par1 (by rw [← parity_eq, ← parity_eq]; exact hp) hA.2 hB.2
  set F : Word → Word := fun A x => if x ∈ R ∧ A x ≠ .s then .e else A x with hF
  have fs : ∀ A, nl R (F A) .s = nl R A .s := fun A => Finset.sum_congr rfl fun x hx => by by_cases k : A x = .s <;> simp [hF, hx, k]
  have f0 : ∀ A, nl R (F A) .c = 0 ∧ nl R (F A) .d = 0 := fun A => ⟨Finset.sum_eq_zero fun x hx => by by_cases k : A x = .s <;> simp [hF, hx, k], Finset.sum_eq_zero fun x hx => by by_cases k : A x = .s <;> simp [hF, hx, k]⟩
  have m : Reach R (R.card * (20 * D)) 0 (F A) (F B) := by
    refine perm h (F B) _ (F A) (by unfold ns; rw [(f0 A).1, fs]; have := hA.2; omega) ?_ (fun x hx => by simp [hF, hx, ho x hx]) (Finset.card_filter_le _ _)
    have b1 := nl_sum (R := R) (w := F A); have b2 := nl_sum (R := R) (w := F B)
    have := fs A; have := fs B; have := f0 A; have := f0 B
    intro a; cases a <;> omega
  exact (((flat A R subset_rfl).trans m).trans (flat B R subset_rfl).symm).mono (by omega) (by omega)

/-! ## A blank -/
theorem mob (h : FH.Mobile R w) : ∃ w', Reach R 1 0 w w' ∧ ∃ x ∈ R, (w' x).blank = true := by
  rcases h with h | ⟨x, hx, y, hy, a, s, e⟩
  · exact ⟨w, (Reach.refl w).mono (by omega) le_rfl, h⟩
  · obtain ⟨w', a, -, b⟩ := conv hx hy a e s; exact ⟨w', a, b⟩
theorem mobP (h : Rect R D) (hM : 0 < R.card) (w : Word) : ∃ w', Reach R 1 1 w w' ∧ ∃ x ∈ R, (w' x).blank = true := by
  by_cases b : ∃ x ∈ R, w x ≠ .s
  · obtain ⟨x, hx, k⟩ := b
    by_cases c : (w x).blank = true
    · exact ⟨w, (Reach.refl w).mono (by omega) (by omega), x, hx, c⟩
    · have : w x = .c := by cases e : w x <;> simp_all [Letter.blank]
      exact ⟨_, pn (a := .e) hx (by rw [this]; rfl), x, hx, by simp [Letter.blank]⟩
  · push_neg at b
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hM
    obtain ⟨y, hy, a⟩ := has_nbr h hx
    obtain ⟨w', a, -, c⟩ := conv (w := w) hx hy a (by rw [b x hx, b y hy]) (by rw [b x hx]; rfl)
    exact ⟨w', a.mono le_rfl (by omega), c⟩
end FH.R7
