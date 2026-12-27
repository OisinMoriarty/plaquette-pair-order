/-
FH.R4_Refl1: runs of lists of actions, site by site. `run_iff`: a list runs from `w` to `v` iff at every site the chain of its matrix units runs. `TV l x`: the units at the site `x` with their times.
No axioms, no `sorry`.
-/
import FH.Core
import FH.Potential
import Mathlib.Data.List.Sort
noncomputable section
namespace FH.R4
open FH
/-- entry of the history of one site: time, old and new letter, pin -/
abbrev En := ℝ × Letter × Letter × Bool
def UV (x : Site) (a : Timed) : List En := (a.us.filter fun u => decide (u.x = x)).map fun u => (a.t, u.a, u.a', a.pin)
def TV (l : List Timed) (x : Site) : List En := l.flatMap (UV x)
def chain : List En → Letter → Option Letter
  | [], c => some c
  | q :: l, c => if c = q.2.1 then chain l q.2.2.1 else none
theorem chain_append (l l' : List En) (c : Letter) : chain (l ++ l') c = (chain l c).bind (chain l') := by
  induction l generalizing c with
  | nil => rfl
  | cons q l ih => simp only [List.cons_append, chain]; split_ifs <;> [exact ih _; rfl]
theorem runUnits_iff (t : ℝ) (p : Bool) : ∀ (us : List Unit1) (w v : Word), runUnits us w = some v ↔ ∀ x, chain (UV x ⟨t, us, p⟩) (w x) = some (v x) := by
  intro us
  induction us with
  | nil => intro w v; simp only [runUnits, UV, List.filter_nil, List.map_nil, chain, Option.some.injEq]; exact funext_iff
  | cons u us ih =>
    intro w v
    have key : ∀ (w1 : Word) x, w1 = Function.update w u.x u.a' → w u.x = u.a → chain (UV x ⟨t, u :: us, p⟩) (w x) = chain (UV x ⟨t, us, p⟩) (w1 x) := by
      intro w1 x e h
      unfold UV; dsimp only; rw [List.filter_cons]
      by_cases hx : u.x = x
      · subst hx; rw [if_pos (by simp)]; simp only [List.map_cons, chain, h, if_true]; rw [e]; simp
      · rw [if_neg (by simpa using hx), e, Function.update_of_ne (Ne.symm hx)]
    simp only [runUnits, Unit1.app]
    by_cases h : w u.x = u.a
    · rw [if_pos h, Option.bind_some, ih]
      exact forall_congr' fun x => by rw [key _ x rfl h]
    · rw [if_neg h]
      simp only [Option.bind_none, reduceCtorEq, false_iff, not_forall]
      refine ⟨u.x, ?_⟩
      unfold UV; dsimp only; rw [List.filter_cons, if_pos (by simp)]
      simp only [List.map_cons, chain]; rw [if_neg h]; simp
/-- **a list of actions runs iff it runs at every site** -/
theorem run_iff : ∀ (l : List Timed) (w v : Word), run l w = some v ↔ ∀ x, chain (TV l x) (w x) = some (v x) := by
  intro l
  induction l with
  | nil => intro w v; simp only [run, TV, List.flatMap_nil, chain, Option.some.injEq]; exact funext_iff
  | cons a l ih =>
    intro w v
    have e : ∀ x, TV (a :: l) x = UV x a ++ TV l x := fun x => rfl
    simp only [run, e, chain_append]
    constructor
    · intro h
      obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      intro x
      have := (runUnits_iff a.t a.pin a.us w w1).1 h1 x
      rw [this, Option.bind_some]; exact (ih w1 v).1 h2 x
    · intro h
      have : ∀ x, ∃ c, chain (UV x a) (w x) = some c ∧ chain (TV l x) c = some (v x) := fun x => Option.bind_eq_some_iff.1 (h x)
      choose w1 h1 h2 using this
      exact Option.bind_eq_some_iff.2 ⟨w1, (runUnits_iff a.t a.pin a.us w w1).2 h1, (ih w1 v).2 h2⟩
theorem run_some_iff (l : List Timed) (w : Word) : (∃ v, run l w = some v) ↔ ∀ x, ∃ c, chain (TV l x) (w x) = some c := by
  constructor
  · rintro ⟨v, h⟩ x; exact ⟨_, (run_iff l w v).1 h x⟩
  · intro h; choose v hv using h; exact ⟨v, (run_iff l w v).2 hv⟩
theorem mem_TV {l : List Timed} {x : Site} {q : En} : q ∈ TV l x ↔ ∃ a ∈ l, ∃ u ∈ a.us, u.x = x ∧ q = (a.t, u.a, u.a', a.pin) := by
  unfold TV UV; simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨a, h1, u, ⟨h2, h3⟩, h4⟩ => ⟨a, h1, u, h2, h3, h4.symm⟩, fun ⟨a, h1, u, h2, h3, h4⟩ => ⟨a, h1, u, ⟨h2, h3⟩, h4.symm⟩⟩
theorem TV_filter (l : List Timed) (p : ℝ → Bool) (x : Site) : TV (l.filter fun a => p a.t) x = (TV l x).filter fun q => p q.1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : ∀ a (l : List Timed), TV (a :: l) x = UV x a ++ TV l x := fun _ _ => rfl
    rw [List.filter_cons, e, List.filter_append, ← ih]
    split_ifs with h
    · rw [e]; congr 1; symm; rw [List.filter_eq_self]; intro q hq
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq; exact h
    · rw [show (UV x a).filter (fun q => p q.1) = [] from List.filter_eq_nil_iff.2 fun q hq => ?_, List.nil_append]
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq; exact h
/-- strict order of the times -/
def Srt (l : List En) : Prop := l.Pairwise fun q q' => q.1 < q'.1
theorem Srt.eq {l l' : List En} (h : Srt l) (h' : Srt l') (hm : ∀ q, q ∈ l ↔ q ∈ l') : l = l' := by
  haveI : IsIrrefl En fun q q' => q.1 < q'.1 := ⟨fun _ => lt_irrefl _⟩
  haveI : IsAntisymm En fun q q' => q.1 < q'.1 := ⟨fun _ _ a b => absurd (a.trans b) (lt_irrefl _)⟩
  exact List.Sorted.eq_of_mem_iff h h' hm
/-- in a sorted list the part up to `t` is a prefix, so it runs if the list runs -/
theorem chain_upto {l : List En} (h : Srt l) (t : ℝ) {c : Letter} (hc : ∃ c', chain l c = some c') : ∃ c', chain (l.filter fun q => decide (q.1 ≤ t)) c = some c' := by
  induction l generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨c', hc⟩ := hc
    simp only [chain] at hc
    split_ifs at hc with he
    rw [List.filter_cons]
    split_ifs with hq
    · simp only [chain, if_pos he]; exact ih h2 ⟨c', hc⟩
    · rw [List.filter_eq_nil_iff.2 fun q' hq' => ?_]
      · exact ⟨c, rfl⟩
      · have := h1 q' hq'; simp only [decide_eq_true_eq] at hq ⊢; linarith
/-- no action has two units at one site -/
def One (l : List Timed) (x : Site) : Prop := ∀ a ∈ l, (a.us.filter fun u => decide (u.x = x)).length ≤ 1
/-- times of the actions that touch `x` are different -/
def Dst (l : List Timed) (x : Site) : Prop := l.Pairwise fun a a' => (∃ u ∈ a.us, u.x = x) → (∃ u ∈ a'.us, u.x = x) → a.t ≠ a'.t
theorem chron_perm (l : List Timed) : (chron l).Perm l := List.mergeSort_perm _ _
theorem chron_le (l : List Timed) : (chron l).Pairwise fun a b => a.t ≤ b.t := by
  have := List.sorted_mergeSort (le := fun a b : Timed => decide (a.t ≤ b.t)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
  exact this.imp fun h => by simpa using h
theorem srt_chron {l : List Timed} {x : Site} (h1 : One l x) (h2 : Dst l x) : Srt (TV (chron l) x) := by
  unfold Srt TV
  rw [List.pairwise_flatMap]
  refine ⟨fun a ha => ?_, ?_⟩
  · have := h1 a ((chron_perm l).mem_iff.1 ha)
    have : (UV x a).length ≤ 1 := by unfold UV; rwa [List.length_map]
    match hu : UV x a, this with
    | [], _ => exact List.Pairwise.nil
    | [q], _ => exact List.pairwise_singleton _ _
  · have h3 : (chron l).Pairwise fun a a' => (∃ u ∈ a.us, u.x = x) → (∃ u ∈ a'.us, u.x = x) → a.t ≠ a'.t :=
      ((chron_perm l).symm.pairwise h2 fun h u v => (h v u).symm)
    refine ((chron_le l).and h3).imp fun ⟨a1, a2⟩ q hq q' hq' => ?_
    unfold UV at hq hq'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hq'
    have k1 := List.mem_filter.1 hu; have k2 := List.mem_filter.1 hu'
    exact lt_of_le_of_ne a1 (a2 ⟨u, k1.1, by simpa using k1.2⟩ ⟨u', k2.1, by simpa using k2.2⟩)
theorem mem_TV_chron {l : List Timed} {x : Site} {q : En} : q ∈ TV (chron l) x ↔ q ∈ TV l x := by
  rw [mem_TV, mem_TV]; exact exists_congr fun a => by rw [(chron_perm l).mem_iff]
theorem One.filter {l : List Timed} {x : Site} (h : One l x) (p : Timed → Bool) : One (l.filter p) x := fun a ha => h a (List.mem_of_mem_filter ha)
theorem Dst.filter {l : List Timed} {x : Site} (h : Dst l x) (p : Timed → Bool) : Dst (l.filter p) x := List.Pairwise.filter p h
/-- the word at time `t`, site by site -/
theorem wordAt_site {l : List Timed} {w : Word} (h1 : ∀ x, One l x) (h2 : ∀ x, Dst l x) (h : ∀ x, ∃ c, chain (TV (chron l) x) (w x) = some c) (t : ℝ) (x : Site) :
    some (wordAt w l t x) = chain ((TV (chron l) x).filter fun q => decide (q.1 ≤ t)) (w x) := by
  have e : ∀ x, TV (chron (l.filter fun a => decide (a.t ≤ t))) x = (TV (chron l) x).filter fun q => decide (q.1 ≤ t) := fun x => by
    refine (srt_chron ((h1 x).filter _) ((h2 x).filter _)).eq ((srt_chron (h1 x) (h2 x)).filter _) fun q => ?_
    rw [mem_TV_chron, List.mem_filter, mem_TV_chron, TV_filter l (fun s => decide (s ≤ t)) x, List.mem_filter]
  obtain ⟨v, hv⟩ := (run_some_iff (chron (l.filter fun a => decide (a.t ≤ t))) w).2 fun x => by
    rw [e]; exact chain_upto (srt_chron (h1 x) (h2 x)) t (h x)
  unfold wordAt; rw [hv, Option.getD_some, ← e]; exact ((run_iff _ _ _).1 hv x).symm
#print axioms run_iff
#print axioms wordAt_site
end FH.R4
