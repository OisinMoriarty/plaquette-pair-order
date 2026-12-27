/-
FH.KG_Rec: **identification of the records**: inside the block, given one time for every crossing, the copy `i` carries the record of the cell at times in the windows, chosen for each half-action separately: the time of the
crossing at an interface, the time given in advance at an outer face. So its open kernel is that of the cut box (`rec_id`). No axioms, no `sorry`.
-/
import FH.KG_Cells
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
/-- different places -/
def Rd (a b : Action) : Prop := a.t = b.t → a.u.x ≠ b.u.x
theorem Rd.symm {a b : Action} (h : Rd a b) : Rd b a := fun h1 h2 => h h1.symm h2.symm
theorem sep_eq {l l' : List Action} (h : l.Pairwise Rd) (h' : l'.Pairwise Rd) (hm : ∀ a, a ∈ l ↔ a ∈ l') (x : Site) (t : ℝ) :
    alx x (fib t (l.map toT)) = alx x (fib t (l'.map toT)) := by
  have nd : ∀ {l : List Action}, l.Pairwise Rd → l.Nodup := fun h => h.imp fun h e => by subst e; exact h rfl rfl
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup (nd h) (nd h')).2 hm
  have e : ∀ l : List Action, alx x (fib t (l.map toT)) = (l.filter fun a => decide (a.t = t ∧ a.u.x = x)).map fun a => (a.t, [a.u], false) := fun l => by
    unfold alx fib; rw [List.filter_map, List.filter_map, List.filter_filter, List.map_map]
    rw [show (l.filter fun a => (((fun a : Timed => decide (∃ u ∈ a.us, u.x = x)) ∘ toT) a && ((fun a : Timed => decide (a.t = t)) ∘ toT) a)) = l.filter fun a => decide (a.t = t ∧ a.u.x = x) from
      List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp [toT, and_comm]]
    refine List.map_congr_left fun a ha => ?_
    have := (of_decide_eq_true (List.mem_filter.1 ha).2).2
    simp [toT, this]
  rw [e, e]
  have p := hp.filter fun a => decide (a.t = t ∧ a.u.x = x)
  have hd := h.filter fun a => decide (a.t = t ∧ a.u.x = x)
  have hk : ∀ a ∈ l.filter fun a => decide (a.t = t ∧ a.u.x = x), a.t = t ∧ a.u.x = x := fun a ha => of_decide_eq_true (List.mem_filter.1 ha).2
  congr 1
  generalize l.filter (fun a => decide (a.t = t ∧ a.u.x = x)) = k at p hd hk
  generalize l'.filter (fun a => decide (a.t = t ∧ a.u.x = x)) = k' at p
  match k, hd with
  | [], _ => exact p.symm.eq_nil.symm
  | [a], _ => exact (List.perm_singleton.1 p.symm).symm
  | a :: b :: s, hd =>
    have ha := hk a (by simp); have hb := hk b (by simp)
    exact absurd (ha.2.trans hb.2.symm) ((List.pairwise_cons.1 hd).1 b (by simp) (ha.1.trans hb.1.symm))
variable {m : ℕ} {hm : 0 < m} {r : CellRec} (G : Geo m hm r) {n1 n2 n3 : ℕ} {h3 : 0 < n3}
theorem hi_t (i : Ix) (j : Fin r.n) (s : ℝ) : (hiA m r i j s).t = s + i.2.2 * m := rfl
theorem lo_t (i : Ix) (j : Fin r.n) (s : ℝ) : (loA m r i j s).t = s + i.2.2 * m := rfl
theorem hi_x (i : Ix) (j : Fin r.n) (s : ℝ) : (hiA m r i j s).u.x = ((r.ev j).xhi.1 + i.1 * m, (r.ev j).xhi.2 + i.2.1 * m) := rfl
theorem lo_x (i : Ix) (j : Fin r.n) (s : ℝ) : (loA m r i j s).u.x = ((r.ev j).xlo.1 + i.1 * m, (r.ev j).xlo.2 + i.2.1 * m) := rfl
include G
theorem hi_in {i : Ix} {j : Fin r.n} {s : ℝ} (h : s ∈ (r.ev j).mid) : inB (cb m hm r.y i) (hiA m r i j s) := by
  have := mid_in G h
  exact ⟨own_mem G i j, by rw [hi_t]; simp only [cb]; linarith [this.1], by rw [hi_t, cb_t1]; linarith [this.2]⟩
theorem lo_in {i : Ix} {j : Fin r.n} {s : ℝ} (h : s ∈ (r.ev j).mid) : inB (cb m hm r.y i) (loA m r i j s) := by
  have := mid_in G h
  exact ⟨lo_mem G i j, by rw [lo_t]; simp only [cb]; linarith [this.1], by rw [lo_t, cb_t1]; linarith [this.2]⟩
theorem hl_x (h2 : 2 ≤ m) (i : Ix) (j : Fin r.n) : ((r.ev j).xhi.1 + i.1 * m, (r.ev j).xhi.2 + i.2.1 * m) ≠ ((r.ev j).xlo.1 + (i.1 : ℤ) * m, (r.ev j).xlo.2 + (i.2.1 : ℤ) * m) := by
  obtain ⟨h, -, -⟩ := co G j
  intro e; simp only [Prod.mk.injEq] at e
  split_ifs at h <;> omega
/-- actions of one copy at different places -/
theorem rd_hh {i : Ix} {j j' : Fin r.n} {s s' : ℝ} (h : s ∈ (r.ev j).mid) (h' : s' ∈ (r.ev j').mid) (hne : j ≠ j') : Rd (hiA m r i j s) (hiA m r i j' s') := fun e _ => by
  rw [hi_t, hi_t, add_left_inj] at e; exact hne (mid_uniq G h (e ▸ h'))
theorem rd_ll {i : Ix} {j j' : Fin r.n} {s s' : ℝ} (h : s ∈ (r.ev j).mid) (h' : s' ∈ (r.ev j').mid) (hne : j ≠ j') : Rd (loA m r i j s) (loA m r i j' s') := fun e _ => by
  rw [lo_t, lo_t, add_left_inj] at e; exact hne (mid_uniq G h (e ▸ h'))
theorem rd_hl (h2 : 2 ≤ m) {i : Ix} {j j' : Fin r.n} {s s' : ℝ} (h : s ∈ (r.ev j).mid) (h' : s' ∈ (r.ev j').mid) : Rd (hiA m r i j s) (loA m r i j' s') := fun e => by
  rw [hi_t, lo_t, add_left_inj] at e
  have := mid_uniq G h (e ▸ h'); subst this
  exact hl_x G h2 i j
omit G in
theorem data_map (i : Ix) (t t' : Fin r.n → ℝ) : (r.data t t').acts.map (Action.shiftBy (i.1 * m) (i.2.1 * m) (i.2.2 * m)) = (List.ofFn fun j => hiA m r i j (t j)) ++ List.ofFn fun j => loA m r i j (t' j) := by
  unfold CellRec.data; rw [List.map_append, List.map_ofFn, List.map_ofFn]; rfl
theorem data_rd (h2 : 2 ≤ m) (i : Ix) {t t' : Fin r.n → ℝ} (ht : t ∈ r.times) (ht' : t' ∈ r.times) : ((List.ofFn fun j => hiA m r i j (t j)) ++ List.ofFn fun j => loA m r i j (t' j)).Pairwise Rd := by
  rw [List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
  refine ⟨fun j j' h => rd_hh G (ht j) (ht j') h.ne, fun j j' h => rd_ll G (ht' j) (ht' j') h.ne, fun a ha b hb => ?_⟩
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha; obtain ⟨j', rfl⟩ := (List.mem_ofFn' _ _).1 hb
  exact rd_hl G h2 (ht j) (ht' j')
omit G
open Classical in
/-- the part of a copy that lies in the outer faces, as in `CellRec.block` -/
theorem out_mem (tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ) (i : Ix) (a : Action) :
    (a ∈ (r.data (tt i.1 i.2.1 i.2.2 true) (tt i.1 i.2.1 i.2.2 false)).acts.filterMap fun b =>
      let out : Bool := match b.f with
        | .x1lo => i.1 = 0 | .x1hi => i.1 + 1 = n1 | .x2lo => i.2.1 = 0 | .x2hi => i.2.1 + 1 = n2 | _ => false
      if out then some (b.shiftBy (i.1 * m) (i.2.1 * m) (i.2.2 * m)) else none) ↔
    (∃ j, outHi n1 n2 r i j ∧ a = hiA m r i j (tt i.1 i.2.1 i.2.2 true j)) ∨ ∃ j, outLo r i j ∧ a = loA m r i j (tt i.1 i.2.1 i.2.2 false j) := by
  rw [List.mem_filterMap]
  unfold CellRec.data
  simp only [List.mem_append, List.mem_ofFn', Set.mem_range, or_and_right, exists_or, exists_exists_eq_and]
  refine or_congr (exists_congr fun j => ?_) (exists_congr fun j => ?_)
  · unfold outHi hiA CutEv.actHi CutEv.fhi
    by_cases c : (r.ev j).hor = true
    · simp only [c, if_true]
      by_cases d : i.1 + 1 = n1 <;> simp [d, eq_comm]
    · simp only [c, if_false, Bool.false_eq_true]
      by_cases d : i.2.1 + 1 = n2 <;> simp [d, eq_comm]
  · unfold outLo loA CutEv.actLo CutEv.flo
    by_cases c : (r.ev j).hor = true
    · simp only [c, if_true]
      by_cases d : i.1 = 0 <;> simp [d, eq_comm]
    · simp only [c, if_false, Bool.false_eq_true]
      by_cases d : i.2.1 = 0 <;> simp [d, eq_comm]
theorem block_mem (tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ) (a : Action) : a ∈ (r.block m n1 n2 n3 tt).acts ↔
    ∃ i ∈ II n1 n2 n3, (∃ j, outHi n1 n2 r i j ∧ a = hiA m r i j (tt i.1 i.2.1 i.2.2 true j)) ∨ ∃ j, outLo r i j ∧ a = loA m r i j (tt i.1 i.2.1 i.2.2 false j) := by
  classical
  unfold CellRec.block
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i1, h1, i2, h2, i3, h3, h⟩
    exact ⟨(i1, i2, i3), mem_II.2 ⟨h1, h2, h3⟩, (out_mem tt (i1, i2, i3) a).1 (by convert h)⟩
  · rintro ⟨⟨i1, i2, i3⟩, hi, h⟩
    obtain ⟨h1, h2, h3⟩ := mem_II.1 hi
    exact ⟨i1, h1, i2, h2, i3, h3, by have := (out_mem tt (i1, i2, i3) a).2 h; convert this⟩
include G
theorem block_in {tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ} (htt : ∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) {a : Action} (h : a ∈ (r.block m n1 n2 n3 tt).acts) : ∃ i ∈ II n1 n2 n3, inB (cb m hm r.y i) a := by
  obtain ⟨i, hi, ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩⟩ := (block_mem tt a).1 h
  · exact ⟨i, hi, hi_in G (htt _ _ _ _ j)⟩
  · exact ⟨i, hi, lo_in G (htt _ _ _ _ j)⟩
theorem block_rd (h2 : 2 ≤ m) {tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ} (htt : ∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) : (r.block m n1 n2 n3 tt).acts.Pairwise Rd := by
  classical
  have key : ∀ (i i' : Ix) (a b : Action), i ≠ i' → (∃ j, outHi n1 n2 r i j ∧ a = hiA m r i j (tt i.1 i.2.1 i.2.2 true j)) ∨ (∃ j, outLo r i j ∧ a = loA m r i j (tt i.1 i.2.1 i.2.2 false j)) →
      (∃ j, outHi n1 n2 r i' j ∧ b = hiA m r i' j (tt i'.1 i'.2.1 i'.2.2 true j)) ∨ (∃ j, outLo r i' j ∧ b = loA m r i' j (tt i'.1 i'.2.1 i'.2.2 false j)) → Rd a b := fun i i' a b hne ha hb e e' => by
    have h1 : inB (cb m hm r.y i) a := by rcases ha with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩; exacts [hi_in G (htt _ _ _ _ j), lo_in G (htt _ _ _ _ j)]
    have h2 : inB (cb m hm r.y i') b := by rcases hb with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩; exacts [hi_in G (htt _ _ _ _ j), lo_in G (htt _ _ _ _ j)]
    unfold inB at h1 h2; rw [e, e'] at h1
    exact hne (cb_uniq h1.1 h1.2 h2.1 h2.2)
  have lt : ∀ n, (List.range n).Pairwise fun a b => a ≠ b := fun n => List.nodup_range
  unfold CellRec.block; dsimp only
  refine List.pairwise_flatMap.2 ⟨fun i1 _ => List.pairwise_flatMap.2 ⟨fun i2 _ => List.pairwise_flatMap.2 ⟨fun i3 _ => ?_, (lt _).imp fun {i3 i3'} hne a ha b hb => ?_⟩, (lt _).imp fun {i2 i2'} hne a ha b hb => ?_⟩, (lt _).imp fun {i1 i1'} hne a ha b hb => ?_⟩
  · have D := data_rd G h2 (i1, i2, i3) (htt i1 i2 i3 true) (htt i1 i2 i3 false)
    rw [← data_map, List.pairwise_map] at D
    refine List.pairwise_filterMap.2 (D.imp fun {a b} h c hc c' hc' => ?_)
    split_ifs at hc hc' <;> simp at hc hc'
    subst hc hc'; exact h
  · exact key (i1, i2, i3) (i1, i2, i3') a b (by simpa using hne) ((out_mem tt (i1, i2, i3) a).1 (by convert ha)) ((out_mem tt (i1, i2, i3') b).1 (by convert hb))
  · obtain ⟨i3, -, ha⟩ := List.mem_flatMap.1 ha; obtain ⟨i3', -, hb⟩ := List.mem_flatMap.1 hb
    exact key (i1, i2, i3) (i1, i2', i3') a b (by simp [hne]) ((out_mem tt (i1, i2, i3) a).1 (by convert ha)) ((out_mem tt (i1, i2', i3') b).1 (by convert hb))
  · obtain ⟨i2, -, ha⟩ := List.mem_flatMap.1 ha; obtain ⟨i2', -, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨i3, -, ha⟩ := List.mem_flatMap.1 ha; obtain ⟨i3', -, hb⟩ := List.mem_flatMap.1 hb
    exact key (i1, i2, i3) (i1', i2', i3') a b (by simp [hne]) ((out_mem tt (i1, i2, i3) a).1 (by convert ha)) ((out_mem tt (i1', i2', i3') b).1 (by convert hb))
open Classical in
/-- **the record of a copy inside the block is the record of the cell** -/
theorem rec_id (h2 : 2 ≤ m) (ev : Even m) {tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ} (htt : ∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) {L : List Ev} (sL : Srt L)
    (gd : Good (EE r n1 n2 n3) (fE m r) (KE m r) (L : Multiset Ev)) {i : Ix} (hi : i ∈ II n1 n2 n3) :
    ∃ t ∈ r.times, ∃ t' ∈ r.times, ∀ S : State, PotOk S.P S.Φ → Zfree S 0 .open_ (cb m hm r.y i) (recP (cb m hm r.y i) (r.block m n1 n2 n3 tt) L (r.block m n1 n2 n3 tt).wlo (r.block m n1 n2 n3 tt).wlo) =
      Zfree S 0 .open_ (cutBox m hm r.y) (r.data t t') := by
  obtain ⟨g1, g2⟩ := gd
  -- the time of each crossing
  have ex : ∀ e : Kx r, ∃ s : ℝ, e ∈ EE r n1 n2 n3 → (s, fE m r e) ∈ L ∧ s ∈ KE m r e ∧ ∀ y ∈ L, pc (fE m r) (KE m r) e y.1 y.2 → y = (s, fE m r e) := fun e => by
    by_cases he : e ∈ EE r n1 n2 n3
    swap; · exact ⟨0, fun h => absurd h he⟩
    obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 (g2 e he)
    have h1 : y ∈ (L : Multiset Ev).filter fun x => pc (fE m r) (KE m r) e x.1 x.2 := by rw [hy]; exact Multiset.mem_singleton_self y
    obtain ⟨h1, h4, h5⟩ := Multiset.mem_filter.1 h1
    have ye : y = (y.1, fE m r e) := Prod.ext rfl h4
    refine ⟨y.1, fun _ => ⟨by rw [← ye]; exact h1, h5, fun z hz hp => ?_⟩⟩
    have : z ∈ (L : Multiset Ev).filter fun x => pc (fE m r) (KE m r) e x.1 x.2 := Multiset.mem_filter.2 ⟨hz, hp⟩
    rw [hy] at this; rw [Multiset.mem_singleton.1 this]; exact ye
  choose τ hτ using ex
  let t : Fin r.n → ℝ := fun j => if outHi n1 n2 r i j then tt i.1 i.2.1 i.2.2 true j else τ (i, j) - i.2.2 * m
  let t' : Fin r.n → ℝ := fun j => if outLo r i j then tt i.1 i.2.1 i.2.2 false j else τ (pv r i j, j) - i.2.2 * m
  have ht : t ∈ r.times := fun j => by
    by_cases c : outHi n1 n2 r i j
    · simp only [t, if_pos c]; exact htt _ _ _ _ j
    · simp only [t, if_neg c]; exact (hτ (i, j) (mem_EE.2 ⟨hi, c⟩)).2.1
  have ht' : t' ∈ r.times := fun j => by
    by_cases c : outLo r i j
    · simp only [t', if_pos c]; exact htt _ _ _ _ j
    · simp only [t', if_neg c]
      have := (hτ (pv r i j, j) (pv_mem hi c)).2.1
      unfold KE at this; simp only [Set.mem_setOf_eq, pv_t] at this; exact this
  refine ⟨t, ht, t', ht', fun S hP => ?_⟩
  set lb := r.block m n1 n2 n3 tt with hlb
  -- the actions from the interfaces
  have hvm : ∀ a, a ∈ hv (cb m hm r.y i) L ↔ (∃ j, ¬ outHi n1 n2 r i j ∧ a = hiA m r i j (t j)) ∨ ∃ j, ¬ outLo r i j ∧ a = loA m r i j (t' j) := fun a => by
    unfold hv; rw [List.mem_flatMap]
    constructor
    · rintro ⟨y, hy, ha⟩
      obtain ⟨e, he, hp⟩ := g1 y (Multiset.mem_coe.2 hy)
      obtain ⟨-, hk, hun⟩ := hτ e he
      have hy' := hun y hy hp
      rw [hy'] at ha
      by_cases c1 : i = e.1
      · subst c1
        rw [hv1_own G hk, List.mem_singleton] at ha
        exact Or.inl ⟨e.2, (mem_EE.1 he).2, by rw [ha]; simp only [t, if_neg (mem_EE.1 he).2]⟩
      by_cases c2 : i = nx r e.1 e.2
      · have h5 : ¬ outLo r i e.2 := by rw [c2]; exact nx_out
        refine Or.inr ⟨e.2, h5, ?_⟩
        have : pv r i e.2 = e.1 := by rw [c2, pv_nx]
        simp only [t', if_neg h5, this]
        rw [c2] at ha; rw [hv1_nb G hk, List.mem_singleton, ← c2] at ha
        rw [ha, show i.2.2 = e.1.2.2 by rw [c2, nx_t]]
      · rw [hv1_other G hk c1 c2] at ha; simp at ha
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · obtain ⟨h4, hk, -⟩ := hτ (i, j) (mem_EE.2 ⟨hi, hj⟩)
        refine ⟨_, h4, ?_⟩
        rw [hv1_own G hk, List.mem_singleton]; simp only [t, if_neg hj]
      · obtain ⟨h4, hk, -⟩ := hτ (pv r i j, j) (pv_mem hi hj)
        refine ⟨_, h4, ?_⟩
        have := hv1_nb G hk
        dsimp only at this
        rw [nx_pv hj, pv_t] at this
        rw [this, List.mem_singleton]; simp only [t', if_neg hj]
  -- the actions from the outer faces
  have lbm : ∀ a, a ∈ lb.acts.filter (fun a => inB (cb m hm r.y i) a) ↔ (∃ j, outHi n1 n2 r i j ∧ a = hiA m r i j (t j)) ∨ ∃ j, outLo r i j ∧ a = loA m r i j (t' j) := fun a => by
    rw [List.mem_filter, block_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i', hi', h⟩, hin⟩
      have h1 : inB (cb m hm r.y i') a := by rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩; exacts [hi_in G (htt _ _ _ _ j), lo_in G (htt _ _ _ _ j)]
      have := cb_uniq h1.1 h1.2 hin.1 hin.2; subst this
      rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl ⟨j, hj, by simp only [t, if_pos hj]⟩
      · exact Or.inr ⟨j, hj, by simp only [t', if_pos hj]⟩
    · intro h
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl ⟨j, hj, by simp only [t, if_pos hj]⟩
        · exact Or.inr ⟨j, hj, by simp only [t', if_pos hj]⟩
      · rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        exacts [hi_in G (ht j), lo_in G (ht' j)]
  set rc := recP (cb m hm r.y i) lb L lb.wlo lb.wlo with hrc
  have acts_eq : rc.acts = lb.acts.filter (fun a => inB (cb m hm r.y i) a) ++ hv (cb m hm r.y i) L := rfl
  have memA : ∀ a, a ∈ rc.acts ↔ a ∈ (shR (aI m i) (jI m i) (r.data t t')).acts := fun a => by
    have e : (shR (aI m i) (jI m i) (r.data t t')).acts = (List.ofFn fun j => hiA m r i j (t j)) ++ List.ofFn fun j => loA m r i j (t' j) := by
      rw [← data_map]; unfold shR aI jI; push_cast; rfl
    rw [e, acts_eq, List.mem_append, List.mem_append, lbm, hvm, List.mem_ofFn', List.mem_ofFn']
    simp only [Set.mem_range]
    constructor
    · rintro ((⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩))
      exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩, Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · by_cases c : outHi n1 n2 r i j
        exacts [Or.inl (Or.inl ⟨j, c, rfl⟩), Or.inr (Or.inl ⟨j, c, rfl⟩)]
      · by_cases c : outLo r i j
        exacts [Or.inl (Or.inr ⟨j, c, rfl⟩), Or.inr (Or.inr ⟨j, c, rfl⟩)]
  have rd2 : (shR (aI m i) (jI m i) (r.data t t')).acts.Pairwise Rd := by
    have := data_rd G h2 i ht ht'
    rw [← data_map] at this; unfold shR aI jI; push_cast; exact this
  have rd1 : rc.acts.Pairwise Rd := by
    rw [acts_eq, List.pairwise_append]
    refine ⟨(block_rd G h2 htt).filter _, ?_, fun a ha b hb => ?_⟩
    · unfold hv
      refine List.pairwise_flatMap.2 ⟨fun y _ => ?_, sL.imp fun {y z} hyz a ha b hb e => ?_⟩
      · unfold hv1; split
        · split_ifs <;> simp
        · simp
      · have tt1 : ∀ {y : Ev} {a : Action}, a ∈ hv1 (cb m hm r.y i) y → a.t = y.1 := fun {y a} h => by
          unfold hv1 at h; split at h
          · split_ifs at h <;> simp at h <;> rw [h]
          · simp at h
        rw [tt1 ha, tt1 hb] at e; exact absurd e hyz.ne
    · rcases (lbm a).1 ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> rcases (hvm b).1 hb with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩
      · exact rd_hh G (ht j) (ht j') fun h => hj' (h ▸ hj)
      · exact rd_hl G h2 (ht j) (ht' j')
      · exact (rd_hl G h2 (ht j') (ht' j)).symm
      · exact rd_ll G (ht' j) (ht' j') fun h => hj' (h ▸ hj)
  have in1 : ∀ a ∈ rc.acts, a.u.x ∈ (cb m hm r.y i).sites := fun a ha => by
    rw [acts_eq, List.mem_append, lbm, hvm] at ha
    rcases ha with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [own_mem G i j, lo_mem G i j, own_mem G i j, lo_mem G i j]
  have ew : ∀ x ∈ (cb m hm r.y i).sites, lb.wlo x = r.w ((R3.eAdd (aI m i)).symm x) := fun x hx => by
    rw [mem_cb] at hx
    have m0 : (0 : ℤ) < m := by exact_mod_cast hm
    have z : ∀ (o z : ℤ) (k : ℕ), o + k * m ≤ z → z < o + k * m + m → liftZ m o z = z - k * m := fun o z k h1 h2 => by
      unfold liftZ
      have : (z - o) % m = z - o - k * m := by
        rw [show z - o = (z - o - k * m) + k * m by ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by linarith) (by linarith)]; ring
      rw [this]; ring
    show r.w (liftZ m r.y.1.1 x.1, liftZ m r.y.1.2 x.2) = _
    rw [z _ _ _ hx.1.1 hx.1.2, z _ _ _ hx.2.1 hx.2.2]; rfl
  have evI : ∀ k : ℕ, Even ((k : ℤ) * m) := fun k => Even.mul_left (by exact_mod_cast ev) _
  rw [← zfree_shift hP (a := aI m i) (j := jI m i) (evI _) (evI _) (cb_tr r.y i) (r.data t t')]
  exact zfree_congr hP _ ew ew in1 (fun a ha => in1 a ((memA a).2 ha)) fun x _ s => sep_eq rd1 rd2 memA x s
end FH.KG
#print axioms FH.KG.rec_id
