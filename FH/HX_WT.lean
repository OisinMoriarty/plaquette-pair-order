/-
FH.HX_WT: histories restricted to a box of a division (Lemma B.7(2)): the list of actions at one site (`alx`), the piece lemma (`piece_run`, `piece_word`, `piece_agree`), and the lists of the pieces (`al_piece`).
No axioms, no `sorry`.
-/
import FH.HX_WS
import FH.R4_Refl1
import FH.G_Base
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4
/-! ## sorted lists -/
section gen
variable {α : Type} (tm : α → ℝ)
def So' (l : List α) : Prop := l.Pairwise fun a b => tm a ≤ tm b
theorem fibg_ext : ∀ {l l' : List α}, So' tm l → So' tm l' → (∀ t, l.filter (fun a => decide (tm a = t)) = l'.filter fun a => decide (tm a = t)) → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons b l' => have := h (tm b); simp at this
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => have := h (tm a); simp at this
    | cons b l' =>
      have ha : a ∈ b :: l' := by
        have : a ∈ (a :: l).filter (fun c => decide (tm c = tm a)) := by simp
        rw [h] at this; exact List.mem_of_mem_filter this
      have hb : b ∈ a :: l := by
        have : b ∈ (b :: l').filter (fun c => decide (tm c = tm b)) := by simp
        rw [← h] at this; exact List.mem_of_mem_filter this
      have h1' := List.pairwise_cons.1 h1; have h2' := List.pairwise_cons.1 h2
      have e : tm a = tm b := by
        refine le_antisymm ?_ ?_
        · rcases List.mem_cons.1 hb with h | h; exacts [by rw [h], h1'.1 _ h]
        · rcases List.mem_cons.1 ha with h | h; exacts [by rw [h], h2'.1 _ h]
      have h3 := h (tm a)
      simp only [List.filter_cons, decide_true, if_true, e] at h3
      have hab : a = b := (List.cons.inj h3).1
      subst hab
      congr 1
      refine ih h1'.2 h2'.2 fun t => ?_
      have := h t
      simp only [List.filter_cons] at this ⊢
      split_ifs at this
      · exact (List.cons.inj this).2
      · exact this
theorem split_at {l : List α} (h : So' tm l) (t : ℝ) : l = l.filter (fun a => decide (tm a ≤ t)) ++ l.filter fun a => decide (t < tm a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases ha : tm a ≤ t
    · rw [List.filter_cons, List.filter_cons, if_pos (by simpa using ha), if_neg (by simpa using ha), List.cons_append, ← ih h2]
    · rw [List.filter_eq_nil_iff.2 (fun b hb => ?_), List.nil_append, List.filter_eq_self.2 fun b hb => ?_]
      · rcases List.mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h1 b hb; simp only [decide_eq_true_eq]; linarith
      · rcases List.mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h1 b hb; simp only [decide_eq_true_eq]; linarith
end gen
abbrev Al := ℝ × List Unit1 × Bool
/-- what a history shows at a site -/
def alx (x : Site) (l : List Timed) : List Al := (l.filter fun a => decide (∃ u ∈ a.us, u.x = x)).map fun a => (a.t, a.us.filter (fun u => decide (u.x = x)), a.pin)
theorem alx_append (x l l') : alx x (l ++ l') = alx x l ++ alx x l' := by unfold alx; rw [List.filter_append, List.map_append]
theorem alx_filter (x l) (p : ℝ → Bool) : alx x (l.filter fun a => p a.t) = (alx x l).filter fun q => p q.1 := by
  unfold alx; rw [List.filter_map, List.filter_filter, List.filter_filter]
  congr 1; exact List.filter_congr fun a _ => by simp [Bool.and_comm]
theorem alx_sorted {l : List Timed} (h : So' Timed.t l) (x) : So' Prod.fst (alx x l) := List.pairwise_map.2 (h.filter _)
theorem alx_chron (x l) (t : ℝ) : (alx x (chron l)).filter (fun q => decide (q.1 = t)) = alx x (fib t l) := by
  rw [← alx_filter x (chron l) fun s => decide (s = t)]
  exact congrArg (alx x) (fib_chron t l)
theorem chron_so (l) : So' Timed.t (chron l) := chron_le l
theorem chron_id {l : List Timed} (h : So' Timed.t l) : chron l = l := fibg_ext Timed.t (chron_so l) h fun t => fib_chron t l
def unf (q : Al) : List FH.R4.En := q.2.1.map fun u => (q.1, u.a, u.a', q.2.2)
theorem TV_alx (x l) : TV l x = (alx x l).flatMap unf := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : TV (a :: l) x = UV x a ++ TV l x := rfl
    rw [e, ih, show a :: l = [a] ++ l from rfl, alx_append, List.flatMap_append]
    congr 1
    by_cases h : ∃ u ∈ a.us, u.x = x
    · simp only [alx, List.filter_cons, List.filter_nil, h, decide_true, if_true, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
    · simp only [alx, List.filter_cons, List.filter_nil, h, decide_false, Bool.false_eq_true, if_false, List.map_nil, List.flatMap_nil]
      unfold UV; rw [List.filter_eq_nil_iff.2 fun u hu => by simpa using fun e => h ⟨u, hu, e⟩]; rfl
/-- the letter after a list of actions at a site -/
def ch (L : List Al) (c : Letter) : Option Letter := chain (L.flatMap unf) c
theorem ch_append (L L') (c) : ch (L ++ L') c = (ch L c).bind (ch L') := by unfold ch; rw [List.flatMap_append, chain_append]
theorem run_ch (l w v) : run l w = some v ↔ ∀ x, ch (alx x l) (w x) = some (v x) := by rw [run_iff]; simp only [TV_alx]; rfl
theorem ch_pre {L : List Al} (h : So' Prod.fst L) {c v : Letter} (hc : ch L c = some v) (t : ℝ) : ∃ c1, ch (L.filter fun q => decide (q.1 ≤ t)) c = some c1 := by
  rw [split_at Prod.fst h t, ch_append] at hc
  obtain ⟨c1, h1, -⟩ := Option.bind_eq_some_iff.1 hc; exact ⟨c1, h1⟩
/-- the word at time `t` of a history that runs -/
theorem word_ch {l : List Timed} (hl : So' Timed.t l) {w v : Word} (h : run l w = some v) (t : ℝ) (x : Site) : ch ((alx x l).filter fun q => decide (q.1 ≤ t)) (w x) = some (wordAt w l t x) := by
  have e : chron (l.filter fun a => decide (a.t ≤ t)) = l.filter fun a => decide (a.t ≤ t) := chron_id (hl.filter _)
  have h1 := (run_ch l w v).1 h
  choose c hc using fun x => ch_pre (alx_sorted hl x) (h1 x) t
  have h2 : run (l.filter fun a => decide (a.t ≤ t)) w = some c := (run_ch _ _ _).2 fun x => by rw [alx_filter x l fun s => decide (s ≤ t)]; exact hc x
  unfold wordAt; rw [e, h2]; exact hc x
section piece
variable {l l' : List Timed} (hl : So' Timed.t l) (hl' : So' Timed.t l') {w v u : Word} (hr : run l w = some v) {A : Finset Site} {a b : ℝ} (hab : a < b)
  (hu : ∀ x ∈ A, u x = wordAt w l a x) (hA : ∀ x ∈ A, alx x l' = (alx x l).filter fun q => decide (a < q.1 ∧ q.1 < b)) (hO : ∀ x, x ∉ A → alx x l' = [])
include hl hab in
theorem split3 (x) {t : ℝ} (h1 : a ≤ t) (h2 : t < b) : (alx x l).filter (fun q => decide (q.1 ≤ t)) = (alx x l).filter (fun q => decide (q.1 ≤ a)) ++ ((alx x l).filter fun q => decide (a < q.1 ∧ q.1 < b)).filter fun q => decide (q.1 ≤ t) := by
  conv_lhs => rw [split_at Prod.fst ((alx_sorted hl x).filter _ : So' Prod.fst ((alx x l).filter fun q => decide (q.1 ≤ t))) a]
  rw [List.filter_filter, List.filter_filter, List.filter_filter]
  congr 1
  · refine List.filter_congr fun q _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith⟩
  · refine List.filter_congr fun q _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor
    · exact fun h => ⟨h.2, h.1, by linarith⟩
    · exact fun h => ⟨h.2.1, h.1⟩
include hl hl' hr hab hu hA hO
/-- the piece runs -/
theorem piece_run : ∃ V, run l' u = some V := by
  have h1 := (run_ch l w v).1 hr
  have : ∀ x, ∃ c, ch (alx x l') (u x) = some c := fun x => by
    by_cases hx : x ∈ A
    · have e : alx x l = (alx x l).filter (fun q => decide (q.1 ≤ a)) ++ (((alx x l).filter fun q => decide (a < q.1 ∧ q.1 < b)) ++ (alx x l).filter fun q => decide (b ≤ q.1)) := by
        conv_lhs => rw [split_at Prod.fst (alx_sorted hl x) a, split_at Prod.fst ((alx_sorted hl x).filter _ : So' Prod.fst ((alx x l).filter fun q => decide (a < q.1))) (b - 0)]
        refine congrArg _ ?_
        have so := (alx_sorted hl x).filter (fun q => decide (a < q.1))
        rw [← split_at Prod.fst (so : So' Prod.fst _) (b - 0)]
        clear so
        have so := (alx_sorted hl x)
        generalize alx x l = L at so ⊢
        induction L with
        | nil => rfl
        | cons q L ih =>
          obtain ⟨s1, s2⟩ := List.pairwise_cons.1 so
          have ih := ih s2
          by_cases c1 : a < q.1
          · by_cases c2 : q.1 < b
            · rw [List.filter_cons_of_pos (by simpa using c1), List.filter_cons_of_pos (by simpa using ⟨c1, c2⟩), List.filter_cons_of_neg (by simpa using c2), List.cons_append, ih]
            · have z : L.filter (fun q => decide (a < q.1 ∧ q.1 < b)) = [] := List.filter_eq_nil_iff.2 fun r hr => by
                have := s1 r hr; simp only [decide_eq_true_eq, not_and, not_lt]; intro _; linarith [not_lt.1 c2]
              rw [z, List.nil_append] at ih
              rw [List.filter_cons_of_pos (by simpa using c1), List.filter_cons_of_neg (by simpa using fun _ => not_lt.1 c2), List.filter_cons_of_pos (by simpa using not_lt.1 c2), z, List.nil_append, ih]
          · rw [List.filter_cons_of_neg (by simpa using c1), List.filter_cons_of_neg (by simpa using fun h => absurd h c1), List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; linarith), ih]
      have h2 := h1 x
      rw [e, ch_append, word_ch hl hr a x, Option.bind_some, ch_append] at h2
      obtain ⟨c, h3, -⟩ := Option.bind_eq_some_iff.1 h2
      exact ⟨c, by rw [hA x hx, hu x hx]; exact h3⟩
    · exact ⟨u x, by rw [hO x hx]; rfl⟩
  choose V hV using this
  exact ⟨V, (run_ch _ _ _).2 hV⟩
/-- and shows the same letters -/
theorem piece_word {x : Site} (hx : x ∈ A) {t : ℝ} (h1 : a ≤ t) (h2 : t < b) : wordAt u l' t x = wordAt w l t x := by
  obtain ⟨V, hV⟩ := piece_run hl hl' hr hab hu hA hO
  have a1 := word_ch hl' hV t x
  have a2 := word_ch hl hr t x
  rw [split3 hl hab x h1 h2, ch_append, word_ch hl hr a x, Option.bind_some, ← hA x hx, ← hu x hx, a1] at a2
  exact Option.some.inj a2
theorem piece_agree {X : Finset Cell} (hX : ∀ z ∈ X, z.1 ∈ A ∧ ∀ t ∈ cellTime z.2, a < t ∧ t < b) : AgreeOn X ⟨w, l⟩ ⟨u, l'⟩ := by
  intro z hz
  obtain ⟨h1, h2⟩ := hX z hz
  refine ⟨fun t ht => (piece_word hl hl' hr hab hu hA hO h1 (h2 t ht).1.le (h2 t ht).2).symm, ?_⟩
  have key : ∀ (l : List Timed) (I : ∀ a : Timed, Decidable (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)), ((l.filter fun a => @decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) (I a)).map fun a => (a.t, a.us.filter (fun u => decide (u.x = z.1)), a.pin)) =
      (alx z.1 l).filter fun q => @decide (q.1 ∈ cellTime z.2) (Classical.propDecidable _) := fun l I => by
    unfold alx; rw [List.filter_map, List.filter_filter]
    congr 1; exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp
  dsimp only
  refine (key l _).trans (Eq.trans ?_ (key l' _).symm)
  rw [hA z.1 h1, List.filter_filter]
  refine List.filter_congr fun q _ => ?_
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h, h2 _ h⟩, fun h => h.1⟩
end piece
/-! ## the lists of a piece -/
abbrev Ev := ℝ × FreeEvent
def tmE (y : Ev) : Timed := ⟨y.1, y.2.units, y.2.isPin⟩
def toT (a : Action) : Timed := ⟨a.t, [a.u], false⟩
def inB (B : Box) (a : Action) : Prop := a.u.x ∈ B.sites ∧ B.t0 < a.t ∧ a.t < B.t1
/-- the free event happens inside `B` -/
def inP (B : Box) (t : ℝ) (e : FreeEvent) : Prop := (∀ u ∈ e.units, u.x ∈ B.sites) ∧ B.t0 < t ∧ t < B.t1
open Classical in
/-- half-actions of one event on `B`, as in `FHG.halves` -/
def hv1 (B : Box) (y : Ev) : List Action :=
  match y.2 with
  | .move x h a b a' b' =>
    if B.t0 < y.1 ∧ y.1 < B.t1 then
      if x ∈ B.sites ∧ FH.nbr x h ∉ B.sites then
        let f := if h then Face.x1hi else Face.x2hi
        [⟨y.1, ⟨x, a, a'⟩, f, faceFoot f x y.1, .half⟩]
      else if x ∉ B.sites ∧ FH.nbr x h ∈ B.sites then
        let f := if h then Face.x1lo else Face.x2lo
        [⟨y.1, ⟨FH.nbr x h, b, b'⟩, f, faceFoot f (FH.nbr x h) y.1, .half⟩]
      else []
    else []
  | .pin .. => []
def hv (B : Box) (L : List Ev) : List Action := L.flatMap (hv1 B)
theorem halves_hv (B : Box) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : FHG.halves B ⟨n, ts, ev⟩ = hv B (List.ofFn fun i => (ts i, ev i)) := by
  unfold FHG.halves hv; rw [List.ofFn_eq_map, List.flatMap_map]; rfl
open Classical in
def recP (B : Box) (lam : Record) (L : List Ev) (u v : Word) : Record := ⟨u, v, lam.acts.filter (fun a => inB B a) ++ hv B L⟩
theorem nbr_ne (x h) : FH.nbr x h ≠ x := by unfold FH.nbr; cases h <;> simp [Prod.ext_iff]
theorem al_none {x : Site} {a : Timed} (h : ∀ u ∈ a.us, u.x ≠ x) : alx x [a] = [] := by
  unfold alx; rw [List.filter_eq_nil_iff.2 fun b hb => by rw [List.mem_singleton.1 hb]; simpa using h]; rfl
theorem fib_cons (t : ℝ) (a : Timed) (l) : fib t (a :: l) = (if a.t = t then [a] else []) ++ fib t l := by
  unfold fib; rw [List.filter_cons]; by_cases h : a.t = t <;> simp [h]
variable {B : Box} {lam : Record} {L Ml : List Ev} {x : Site} {t : ℝ}
theorem al_half (hx : x ∈ B.sites) (ht : B.t0 < t ∧ t < B.t1) (hL : ∀ y ∈ L, ¬ inP B y.1 y.2) : alx x (fib t ((hv B L).map toT)) = alx x (fib t (L.map tmE)) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    have ih := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hy := hL y List.mem_cons_self
    rw [show hv B (y :: L) = hv1 B y ++ hv B L from rfl, List.map_append, fib_append, alx_append, ih, List.map_cons, fib_cons, alx_append]
    congr 1
    obtain ⟨s, e⟩ := y
    by_cases hs : s = t
    swap
    · rw [if_neg (show ¬ (tmE (s, e)).t = t from hs)]
      have : fib t ((hv1 B (s, e)).map toT) = [] := by
        unfold fib; rw [List.filter_eq_nil_iff]
        intro a ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        have : c.t = s := by
          unfold hv1 at hc; cases e with
          | move => dsimp only at hc; split_ifs at hc <;> simp at hc <;> rw [hc]
          | pin => simp at hc
        simpa [toT, this] using hs
      rw [this]
    · subst hs
      rw [if_pos (show (tmE (s, e)).t = s from rfl)]
      cases e with
      | pin y a a' =>
        have : y ∉ B.sites := fun h => hy ⟨by simpa [FreeEvent.units] using h, ht⟩
        rw [al_none (by simp only [tmE, FreeEvent.units, List.mem_singleton, forall_eq]; rintro rfl; exact this hx)]; rfl
      | move y h a b a' b' =>
        have hn : ¬ (y ∈ B.sites ∧ FH.nbr y h ∈ B.sites) := fun h' => hy ⟨by simpa [FreeEvent.units] using h', ht⟩
        have nn := nbr_ne y h
        unfold hv1; dsimp only
        rw [if_pos ht]
        by_cases h1 : y ∈ B.sites
        · have h2 : FH.nbr y h ∉ B.sites := fun h' => hn ⟨h1, h'⟩
          rw [if_pos ⟨h1, h2⟩]
          have h3 : FH.nbr y h ≠ x := by rintro rfl; exact h2 hx
          by_cases hxy : y = x
          · subst hxy; simp [alx, fib, toT, tmE, FreeEvent.units, nn, FreeEvent.isPin]
          · simp [alx, fib, toT, tmE, FreeEvent.units, h3, hxy]
        · rw [if_neg fun h' => h1 h'.1]
          have h3 : y ≠ x := by rintro rfl; exact h1 hx
          by_cases h2 : FH.nbr y h ∈ B.sites
          · rw [if_pos ⟨h1, h2⟩]
            by_cases hxy : FH.nbr y h = x
            · subst hxy; simp [alx, fib, toT, tmE, FreeEvent.units, h3, FreeEvent.isPin]
            · simp [alx, fib, toT, tmE, FreeEvent.units, h3, hxy]
          · rw [if_neg fun h' => h2 h'.2]
            have h4 : FH.nbr y h ≠ x := by rintro rfl; exact h2 hx
            simp [alx, fib, tmE, FreeEvent.units, h3, h4]
open Classical in
theorem al_free (hx : x ∈ B.sites) (ht : B.t0 < t ∧ t < B.t1) (hM : ∀ y ∈ Ml, inP B y.1 y.2 ∨ (B.t0 < y.1 ∧ y.1 < B.t1 → ∀ u ∈ y.2.units, u.x ∉ B.sites)) :
    alx x (fib t ((Ml.filter fun y => inP B y.1 y.2).map tmE)) = alx x (fib t (Ml.map tmE)) := by
  induction Ml with
  | nil => rfl
  | cons y L ih =>
    have ih := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have hy := hM y List.mem_cons_self
    by_cases h : inP B y.1 y.2
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, fib_cons, alx_append, ih, List.map_cons, fib_cons, alx_append]
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, fib_cons, alx_append]
      split_ifs with hs
      · have hs : y.1 = t := hs
        rw [al_none fun u hu e => (hy.resolve_left h) (by rw [hs]; exact ht) u hu (by rw [e]; exact hx), List.nil_append]
      · rfl
open Classical in
theorem al_lam (hx : x ∈ B.sites) (ht : B.t0 < t ∧ t < B.t1) (l : List Action) : alx x (fib t ((l.filter fun a => inB B a).map toT)) = alx x (fib t (l.map toT)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : inB B a
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, fib_cons, alx_append, ih, List.map_cons, fib_cons, alx_append]
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, fib_cons, alx_append]
      split_ifs with hs
      · have hs : a.t = t := hs
        rw [al_none, List.nil_append]
        intro u hu e
        rw [show u = a.u by simpa [toT] using hu] at e
        exact h ⟨by rw [e]; exact hx, by rw [hs]; exact ht⟩
      · rfl
open Classical in
/-- **the actions of the piece at a site of its box** -/
theorem al_piece (hx : x ∈ B.sites) (hL : ∀ y ∈ L, ¬ inP B y.1 y.2) (hM : ∀ y ∈ Ml, inP B y.1 y.2 ∨ (B.t0 < y.1 ∧ y.1 < B.t1 → ∀ u ∈ y.2.units, u.x ∉ B.sites)) (u v : Word) {F Fi : List Timed}
    (hF : F.Perm (L.map tmE ++ Ml.map tmE)) (hFi : Fi.Perm ((Ml.filter fun y => inP B y.1 y.2).map tmE)) (dF : F.Pairwise fun a b => a.t ≠ b.t) (dFi : Fi.Pairwise fun a b => a.t ≠ b.t) :
    alx x (chron ((recP B lam L u v).timed ++ Fi)) = (alx x (chron (lam.timed ++ F))).filter fun q => decide (B.t0 < q.1 ∧ q.1 < B.t1) := by
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x) ((alx_sorted (chron_so _) x).filter _) fun t => ?_
  rw [List.filter_comm, alx_chron, alx_chron, fib_append, fib_append, alx_append, alx_append, fib_perm hF dF t, fib_perm hFi dFi t]
  have e : (recP B lam L u v).timed = ((lam.acts.filter fun a => inB B a).map toT) ++ (hv B L).map toT := by unfold Record.timed recP; rw [List.map_append]; rfl
  have e' : lam.timed = lam.acts.map toT := rfl
  rw [e, e', fib_append, alx_append]
  have mem : ∀ {l : List Timed} {q : Al}, q ∈ alx x (fib t l) → q.1 = t := fun hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    simpa [fib] using (List.mem_filter.1 (List.mem_of_mem_filter ha)).2
  by_cases ht : B.t0 < t ∧ t < B.t1
  · have R : ∀ q ∈ alx x (fib t (lam.acts.map toT)) ++ alx x (fib t (L.map tmE ++ Ml.map tmE)), decide (B.t0 < q.1 ∧ q.1 < B.t1) = true := fun q hq => by
      have : q.1 = t := by rcases List.mem_append.1 hq with h | h <;> exact mem h
      rw [this]; simpa using ht
    rw [List.filter_eq_self.2 R]
    rw [al_lam hx ht, al_half hx ht hL, al_free hx ht hM, fib_append, alx_append, List.append_assoc]
  · have R : ∀ q ∈ alx x (fib t (lam.acts.map toT)) ++ alx x (fib t (L.map tmE ++ Ml.map tmE)), ¬ decide (B.t0 < q.1 ∧ q.1 < B.t1) = true := fun q hq => by
      have : q.1 = t := by rcases List.mem_append.1 hq with h | h <;> exact mem h
      rw [this]; simpa using ht
    rw [List.filter_eq_nil_iff.2 R]
    have z : ∀ l : List Timed, (∀ a ∈ l, B.t0 < a.t ∧ a.t < B.t1) → alx x (fib t l) = [] := fun l hl => by
      have : fib t l = [] := List.filter_eq_nil_iff.2 fun a ha => by simp only [decide_eq_true_eq]; rintro rfl; exact ht (hl a ha)
      rw [this]; rfl
    rw [z, z, z]; · rfl
    · intro a ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact (of_decide_eq_true (List.mem_filter.1 hy).2).2
    · intro a ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hc
      unfold hv1 at hy; cases h : y.2 with
      | move => rw [h] at hy; dsimp only at hy; split_ifs at hy <;> simp at hy <;> (rw [hy]; assumption)
      | pin => rw [h] at hy; simp at hy
    · intro a ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact (of_decide_eq_true (List.mem_filter.1 hc).2).2
open Classical in
/-- outside its box the piece does nothing -/
theorem al_out (hx : x ∉ B.sites) (u v : Word) {Fi : List Timed} (hFi : Fi.Perm ((Ml.filter fun y => inP B y.1 y.2).map tmE)) : alx x (chron ((recP B lam L u v).timed ++ Fi)) = [] := by
  unfold alx
  rw [List.filter_eq_nil_iff.2 fun a ha => ?_, List.map_nil]
  simp only [decide_eq_true_eq, not_exists, not_and]
  intro c hc e
  apply hx; rw [← e]
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    rw [show c = d.u by simpa using hc]
    rcases List.mem_append.1 hd with hd | hd
    · exact (of_decide_eq_true (List.mem_filter.1 hd).2).1
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hd
      unfold hv1 at hy; cases h : y.2 with
      | move => rw [h] at hy; dsimp only at hy
                split_ifs at hy with h1 h2 h3 h4 <;> simp at hy <;> rw [hy] <;> first | exact h2.1 | exact (by assumption : _ ∉ _ ∧ _ ∈ _).2
      | pin => rw [h] at hy; simp at hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hFi.mem_iff.1 h)
    exact (of_decide_eq_true (List.mem_filter.1 hy).2).1 c hc
end FH.HX.Cu
#print axioms FH.HX.Cu.piece_agree
#print axioms FH.HX.Cu.al_piece
#print axioms FH.HX.Cu.al_out
