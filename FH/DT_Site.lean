/-
FH.DT_Site: one history of the torus seen from a cut box at an arbitrary placement (Lemma D.11, l. 3295-3297): the time circle is opened at `t0`, the actions at a site keep their cyclic order when the times are moved
(`Bx`, `ord`), so the box history runs from the word at `t0` back to itself (`bx_run`), and at every time outside the moved intervals it shows the letters of the torus history (`bx_word`). No axioms, no `sorry`.
-/
import FH.HX_WZR
import FH.KQ_R13
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4
/-- position on the circle opened at `t0` -/
def rr (m : ℕ) (t0 t : ℝ) : ℝ := if t0 < t then t else t + m
theorem liftR_rr {m : ℕ} {t0 t : ℝ} (h0 : 0 ≤ t0) (h1 : t0 < m) (h2 : 0 < t) (h3 : t < m) (h4 : t ≠ t0) : liftR m t0 t = rr m t0 t := by
  have m0 : (0 : ℝ) < m := by linarith
  unfold liftR rr
  split_ifs with h
  · rw [show ⌊(t - t0) / m⌋ = 0 from Int.floor_eq_zero_iff.2 ⟨div_nonneg (by linarith) m0.le, by rw [div_lt_one m0]; linarith⟩]; simp
  · have h : t < t0 := lt_of_le_of_ne (not_lt.1 h) h4
    rw [show ⌊(t - t0) / m⌋ = -1 from Int.floor_eq_iff.2 ⟨by push_cast; rw [le_div_iff₀ m0]; linarith, by push_cast; rw [div_lt_iff₀ m0]; linarith⟩]; push_cast; ring
theorem chain_map {f : En → En} (hf : ∀ q, (f q).2 = q.2) : ∀ (l : List En) (c : Letter), chain (l.map f) c = chain l c
  | [], c => rfl
  | q :: l, c => by simp only [List.map_cons, chain, hf]; split_ifs <;> [exact chain_map hf l _; rfl]
section core
variable {m n : ℕ} (hm : 2 ≤ m) {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt m m w ts ev)
/-- the actions of the torus history at the class of `x` -/
abbrev Tx (m : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (x : Site) : List En := TV (bT m ts ev) (FHG.redT m x)
include hm D
theorem word_T (t : ℝ) (x : Site) : some (wordAt w (bT m ts ev) t (FHG.redT m x)) = chain ((Tx m ts ev x).filter fun q => decide (q.1 ≤ t)) (w (FHG.redT m x)) := by
  have o : ∀ x, One (bT m ts ev) x := fun x a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact unit_one hm _ _ (fun u v h => h) x
  have s : ∀ x, Dst (bT m ts ev) x := fun x => List.pairwise_ofFn.2 fun i j h _ _ => (D.mono h).ne
  have b := wordAt_site o s (fun x => by rw [chron_bT D.mono]; exact ⟨_, D.run x⟩) t (FHG.redT m x)
  rwa [chron_bT D.mono] at b
theorem srt_Tx (x : Site) : FH.R4.Srt (Tx m ts ev x) := srt_bT hm D.mono _
theorem Tx_split (x : Site) (t : ℝ) : Tx m ts ev x = (Tx m ts ev x).filter (fun q => decide (q.1 ≤ t)) ++ (Tx m ts ev x).filter fun q => decide (t < q.1) :=
  FH.HX.Cu.split_at (α := En) Prod.fst ((srt_Tx hm D x).imp fun h => h.le) t
/-- a list of actions that shows on the sites `R` the actions of the torus, the action `i` at the time `ψ i x` -/
structure Bx (m : ℕ) (ev : Fin n → FreeEvent) (R : Finset Site) (l : List Timed) (ψ : Fin n → Site → ℝ) : Prop where
  one : ∀ x, One l x
  dst : ∀ x, Dst l x
  mem : ∀ x (q : En), q ∈ TV l x ↔ x ∈ R ∧ ∃ i, Has m (ev i) x q.2.1 q.2.2.1 ∧ q.1 = ψ i x ∧ q.2.2.2 = (ev i).isPin
variable {R : Finset Site} {l : List Timed} {ψ : Fin n → Site → ℝ} (B : Bx m ev R l ψ) {t0 : ℝ} (ne : ∀ i, ts i ≠ t0) (ord : ∀ i j x, rr m t0 (ts i) < rr m t0 (ts j) → ψ i x < ψ j x)
include B ne ord
theorem bx_TV {x : Site} (hx : x ∈ R) : ∃ f : En → En, (∀ q, (f q).2 = q.2) ∧ (∀ i, ∀ q : En, q.1 = ts i → (f q).1 = ψ i x) ∧
    TV (chron l) x = ((Tx m ts ev x).filter (fun q => decide (t0 < q.1)) ++ (Tx m ts ev x).filter fun q => decide (q.1 ≤ t0)).map f := by
  classical
  let f : En → En := fun q => (if h : ∃ i, q.1 = ts i then ψ h.choose x else 0, q.2)
  have hf : ∀ i, ∀ q : En, q.1 = ts i → (f q).1 = ψ i x := fun i q h => by
    have h' : ∃ i, q.1 = ts i := ⟨i, h⟩
    simp only [f]; rw [dif_pos h']; congr 1; exact D.mono.injective (h'.choose_spec.symm.trans h)
  have mT : ∀ q, q ∈ Tx m ts ev x ↔ ∃ i, Has m (ev i) x q.2.1 q.2.2.1 ∧ q.1 = ts i ∧ q.2.2.2 = (ev i).isPin := fun q => mem_TVb x q
  refine ⟨f, fun _ => rfl, hf, (srt_chron (B.one x) (B.dst x)).eq ?_ fun q => ?_⟩
  · have key : ∀ q ∈ Tx m ts ev x, ∀ q' ∈ Tx m ts ev x, rr m t0 q.1 < rr m t0 q'.1 → (f q).1 < (f q').1 := fun q hq q' hq' h => by
      obtain ⟨i, -, h1, -⟩ := (mT q).1 hq; obtain ⟨j, -, h2, -⟩ := (mT q').1 hq'
      rw [hf i q h1, hf j q' h2]; exact ord i j x (by rwa [h1, h2] at h)
    have sT := srt_Tx hm D x
    unfold FH.R4.Srt
    rw [List.pairwise_map, List.pairwise_append]
    refine ⟨List.Pairwise.imp_of_mem (fun {q q'} hq hq' h => ?_) (sT.filter _), List.Pairwise.imp_of_mem (fun {q q'} hq hq' h => ?_) (sT.filter _), fun q hq q' hq' => ?_⟩
    · obtain ⟨a1, a2⟩ := List.mem_filter.1 hq; obtain ⟨b1, b2⟩ := List.mem_filter.1 hq'
      simp only [decide_eq_true_eq] at a2 b2
      exact key q a1 q' b1 (by unfold rr; rw [if_pos a2, if_pos b2]; exact h)
    · obtain ⟨a1, a2⟩ := List.mem_filter.1 hq; obtain ⟨b1, b2⟩ := List.mem_filter.1 hq'
      simp only [decide_eq_true_eq] at a2 b2
      exact key q a1 q' b1 (by unfold rr; rw [if_neg (not_lt.2 a2), if_neg (not_lt.2 b2)]; linarith)
    · obtain ⟨a1, a2⟩ := List.mem_filter.1 hq; obtain ⟨b1, b2⟩ := List.mem_filter.1 hq'
      simp only [decide_eq_true_eq] at a2 b2
      refine key q a1 q' b1 ?_
      unfold rr; rw [if_pos a2, if_neg (not_lt.2 b2)]
      obtain ⟨i, -, h1, -⟩ := (mT q).1 a1; obtain ⟨j, -, h2, -⟩ := (mT q').1 b1
      have := D.rng i; have := D.rng j; rw [h1, h2]; linarith
  · rw [mem_TV_chron, B.mem, List.mem_map]
    constructor
    · rintro ⟨-, i, h1, h2, h3⟩
      refine ⟨(ts i, q.2), ?_, Prod.ext ((hf i _ rfl).trans h2.symm) rfl⟩
      have : ((ts i, q.2) : En) ∈ Tx m ts ev x := (mT _).2 ⟨i, h1, rfl, h3⟩
      rw [List.mem_append, List.mem_filter, List.mem_filter]
      rcases lt_or_ge t0 (ts i) with h | h
      · exact Or.inl ⟨this, by simpa using h⟩
      · exact Or.inr ⟨this, by simpa using h⟩
    · rintro ⟨q', hq', rfl⟩
      have : q' ∈ Tx m ts ev x := by rcases List.mem_append.1 hq' with h | h <;> exact List.mem_of_mem_filter h
      obtain ⟨i, h1, h2, h3⟩ := (mT q').1 this
      exact ⟨hx, i, h1, hf i q' h2, h3⟩
theorem bx_off {x : Site} (hx : x ∉ R) : TV (chron l) x = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
  rw [mem_TV_chron, B.mem] at hq; exact hx hq.1
omit B ne ord in
/-- the word at `t0`, periodic -/
theorem A_part (t0 : ℝ) (x : Site) : chain ((Tx m ts ev x).filter fun q => decide (t0 < q.1)) (wordAt w (bT m ts ev) t0 (FHG.redT m x)) = some (w (FHG.redT m x)) := by
  have h := D.run (FHG.redT m x)
  have e := Tx_split hm D x t0
  rw [show TV (bT m ts ev) (FHG.redT m x) = Tx m ts ev x from rfl, e, chain_append, ← word_T hm D, Option.bind_some] at h
  exact h
theorem bx_chain {wr : Word} (hw : ∀ x ∈ R, wr x = wordAt w (bT m ts ev) t0 (FHG.redT m x)) (x : Site) : chain (TV (chron l) x) (wr x) = some (wr x) := by
  by_cases hx : x ∈ R
  · obtain ⟨f, h1, -, h3⟩ := bx_TV hm D B ne ord hx
    rw [h3, chain_map h1, hw x hx, chain_append, A_part hm D, Option.bind_some, word_T hm D]
  · rw [bx_off hm D B ne ord hx]; rfl
theorem bx_run {wr : Word} (hw : ∀ x ∈ R, wr x = wordAt w (bT m ts ev) t0 (FHG.redT m x)) : run (chron l) wr = some wr := (run_iff _ _ _).2 (bx_chain hm D B ne ord hw)
theorem bx_nice {wr : Word} (hw : ∀ x ∈ R, wr x = wordAt w (bT m ts ev) t0 (FHG.redT m x)) : Nice ⟨wr, chron l⟩ :=
  ⟨fun x a ha => B.one x a ((chron_perm _).mem_iff.1 ha), fun x => (chron_perm _).symm.pairwise (B.dst x) fun h u v => (h v u).symm, fun x => srt_chron (B.one x) (B.dst x), fun x => ⟨_, bx_chain hm D B ne ord hw x⟩⟩
/-- **the letters at a time that no moved action has crossed** -/
theorem bx_word {wr : Word} (hw : ∀ x ∈ R, wr x = wordAt w (bT m ts ev) t0 (FHG.redT m x)) (h0 : 0 ≤ t0) (h1 : t0 < m) {x : Site} (hx : x ∈ R) {t : ℝ} (ht : t0 < t ∧ t < t0 + m)
    (hc : ∀ i, ψ i x ≤ t ↔ rr m t0 (ts i) ≤ t) : wordAt wr (chron l) t x = wordAt w (bT m ts ev) (if t < m then t else t - m) (FHG.redT m x) := by
  have N := bx_nice hm D B ne ord hw
  have a := wordAt_site N.one N.dst (fun x => by rw [TV_chron (N.one x) (N.dst x) (N.srt x)]; exact N.rn x) t x
  rw [TV_chron (N.one x) (N.dst x) (N.srt x)] at a
  refine Option.some.inj (a.trans ?_)
  obtain ⟨f, f1, f2, f3⟩ := bx_TV hm D B ne ord hx
  have mT : ∀ q, q ∈ Tx m ts ev x → ∃ i, q.1 = ts i := fun q hq => by obtain ⟨i, -, h, -⟩ := (mem_TVb x q).1 hq; exact ⟨i, h⟩
  have e : ∀ q ∈ Tx m ts ev x, (decide ((f q).1 ≤ t)) = decide (rr m t0 q.1 ≤ t) := fun q hq => by
    obtain ⟨i, h⟩ := mT q hq; rw [f2 i q h, h]; exact decide_eq_decide.2 (hc i)
  have e1 : ((Tx m ts ev x).filter (fun q => decide (t0 < q.1))).filter ((fun q : En => decide (q.1 ≤ t)) ∘ f) = ((Tx m ts ev x).filter (fun q => decide (t0 < q.1))).filter fun q => decide (q.1 ≤ t) :=
    List.filter_congr fun q hq => by
      obtain ⟨a1, a2⟩ := List.mem_filter.1 hq
      simp only [Function.comp]; rw [e q a1]; unfold rr; rw [if_pos (by simpa using a2)]
  have e2 : ((Tx m ts ev x).filter (fun q => decide (q.1 ≤ t0))).filter ((fun q : En => decide (q.1 ≤ t)) ∘ f) = ((Tx m ts ev x).filter (fun q => decide (q.1 ≤ t0))).filter fun q => decide (q.1 + m ≤ t) :=
    List.filter_congr fun q hq => by
      obtain ⟨a1, a2⟩ := List.mem_filter.1 hq
      simp only [Function.comp]; rw [e q a1]; unfold rr; rw [if_neg (not_lt.2 (by simpa using a2))]
  rw [show (chron l) = (⟨wr, chron l⟩ : History).acts from rfl] at f3
  show chain ((TV (chron l) x).filter _) (wr x) = _
  rw [show TV (chron l) x = _ from f3, List.filter_map, chain_map f1, List.filter_append, e1, e2, chain_append, hw x hx, word_T hm D]
  split_ifs with h
  · have z : ((Tx m ts ev x).filter (fun q => decide (q.1 ≤ t0))).filter (fun q => decide (q.1 + m ≤ t)) = [] := List.filter_eq_nil_iff.2 fun q hq => by
      obtain ⟨i, h'⟩ := mT q (List.mem_of_mem_filter hq); have := (D.rng i).1; simp only [decide_eq_true_eq, h']; linarith
    have s : (Tx m ts ev x).filter (fun q => decide (q.1 ≤ t)) = (Tx m ts ev x).filter (fun q => decide (q.1 ≤ t0)) ++ ((Tx m ts ev x).filter fun q => decide (t0 < q.1)).filter fun q => decide (q.1 ≤ t) := by
      conv_lhs => rw [Tx_split hm D x t0, List.filter_append]
      congr 1
      rw [List.filter_eq_self]; intro q hq; have := (List.mem_filter.1 hq).2; simp only [decide_eq_true_eq] at *; linarith
    rw [z, s, chain_append, ← word_T hm D, Option.bind_some]
    cases chain (((Tx m ts ev x).filter fun q => decide (t0 < q.1)).filter fun q => decide (q.1 ≤ t)) (wordAt w (bT m ts ev) t0 (FHG.redT m x)) <;> rfl
  · have z : ((Tx m ts ev x).filter (fun q => decide (t0 < q.1))).filter (fun q => decide (q.1 ≤ t)) = (Tx m ts ev x).filter (fun q => decide (t0 < q.1)) := List.filter_eq_self.2 fun q hq => by
      obtain ⟨i, h'⟩ := mT q (List.mem_of_mem_filter hq); have := (D.rng i).2; simp only [decide_eq_true_eq, h']; linarith
    have s : ((Tx m ts ev x).filter (fun q => decide (q.1 ≤ t0))).filter (fun q => decide (q.1 + m ≤ t)) = (Tx m ts ev x).filter fun q => decide (q.1 ≤ t - m) := by
      rw [List.filter_filter]; refine List.filter_congr fun q _ => ?_
      rw [← Bool.decide_and]; exact decide_eq_decide.2 ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [ht.2]⟩⟩
    rw [z, A_part hm D, Option.bind_some, s]
end core
end FH.DT
#print axioms FH.DT.bx_word
