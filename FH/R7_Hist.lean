/-
FH.R7_Hist: **records of actual histories satisfy the cap order** (item 1 of FH.R7_Ord): Lemma B.4 (l. 693) for the graphs of Part B (`capOrd_B`), Part F (`capOrd_F`) and Part G (`capOrd_G`).
So admission of a candidate record is not made harder by the clause. No axioms, no `sorry`.
-/
import FH.R7_Ord
open MeasureTheory
noncomputable section
namespace FH.R7
open FH FH.Fin
open Classical

/-- `FH.B.B_4_graph` with the two facts that it uses in place of `GraphOk`: labels, and one base per time face (B.3(3)) -/
theorem B4_core {G : FH.B.Graph} (hlab : ∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1) {B : ℕ} {rk : FH.B.RankRule} (hrk : FH.B.RankOk B rk) {Q : Box} (hQ : Q.OnLattice) {f : Face} (hf : f.temporal = true)
    (hj : ∃ j : ℤ, ∀ e ∈ G.crossing Q, G.face Q e = f → FH.B.baseOf Q (G.inner Q e) = j) {i : ℕ} (hi : i ≤ lastLevel B Q.s) {k : ℕ × ℕ} (h1 : k.1 < 2 ^ i) (h2 : k.2 < 2 ^ i) (θ : ℝ) :
    let S := (G.crossing Q).filter fun e => G.face Q e = f ∧ G.site2 Q e ∈ (⟨f, i, k.1, k.2⟩ : Tile).region Q
    let t := fun e => (G.capNode Q e (rk Q G e)).time
    |∑ e ∈ S.filter (fun e => t e < θ), G.sne Q e| ≤ |∑ e ∈ S, G.sne Q e| + 1 ∧
    |∑ e ∈ S.filter (fun e => θ ≤ t e), G.sne Q e| ≤ |∑ e ∈ S, G.sne Q e| + 1 := by
  intro S t
  obtain ⟨p, r, hR, hp⟩ := hrk.temp Q G f hQ hlab hf
  obtain ⟨j, hj⟩ := hj
  let s := FH.B.capTree G Q f (lastLevel B Q.s - i) i k
  have hs : Fin.Sub s _ := FH.B.capTree_sub G Q f (lastLevel B Q.s) i hi k h1 h2
  have hb := FH.B.B_4_time hs hR Q j (rk Q G) hp θ
  simp only at hb
  have hmem : ∀ e, e ∈ s.caps ↔ e ∈ S := fun e => by
    rw [FH.B.capTree_mem hQ]; simp only [S, Finset.mem_filter]
  have hnd : (p ++ r).Nodup := (FH.B.Ranked_perm hR).nodup_iff.2 (FH.B.caps_nodup hQ f _ _ _)
  have conv : ∀ q : ℕ → Bool, ((((p ++ r).filter fun a => decide (a ∈ s.caps)).filter q).map (G.sne Q)).sum =
      ∑ e ∈ S.filter (fun e => q e = true), G.sne Q e := by
    intro q
    rw [← List.sum_toFinset _ ((hnd.filter _).filter _)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq, hmem]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨(FH.B.Ranked_perm hR).mem_iff.2 (hs.caps_sub e ((hmem e).2 a)), a⟩, b⟩
  have ht : ∀ e ∈ S, t e = FH.B.capTime Q j (rk Q G e) := fun e he => by
    have := Finset.mem_filter.1 he
    show FH.B.capTime Q (FH.B.baseOf Q (G.inner Q e)) _ = _
    rw [hj e this.1 this.2.1]
  have c0 := conv fun _ => true
  rw [List.filter_true, Finset.filter_true_of_mem fun _ _ => rfl] at c0
  rw [conv, conv, c0] at hb
  have e1 : S.filter (fun e => t e < θ) = S.filter fun e => decide (FH.B.capTime Q j (rk Q G e) < θ) = true :=
    Finset.filter_congr fun e he => by rw [ht e he, decide_eq_true_eq]
  have e2 : S.filter (fun e => θ ≤ t e) = S.filter fun e => decide (θ ≤ FH.B.capTime Q j (rk Q G e)) = true :=
    Finset.filter_congr fun e he => by rw [ht e he, decide_eq_true_eq]
  rw [e1, e2]; exact hb

theorem level_mono {b B : ℕ} (h0 : 0 < b) (h : b ≤ B) {s : ℝ} (hs : 0 ≤ s) : lastLevel B s ≤ lastLevel b s := by
  unfold lastLevel
  have h0' : (0 : ℝ) < b := by exact_mod_cast h0
  have h' : (b : ℝ) ≤ B := by exact_mod_cast h
  exact Nat.log_mono_right (Nat.floor_le_floor (div_le_div_of_nonneg_left hs h0' h'))
/-- `n_e` with the sign of the inner end is a label -/
theorem sne_lab {G : FH.B.Graph} (hlab : ∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1) {Q : Box} {e : ℕ} (he : e ∈ G.crossing Q) : G.sne Q e = -1 ∨ G.sne Q e = 0 ∨ G.sne Q e = 1 := by
  have := hlab e (Finset.mem_filter.1 he).1
  unfold FH.B.Graph.sne; split <;> omega
/-- **the caps of a cut have the order**. The rank rule may be the one of a finer grain `b ≤ B` (the list has `b = b₀`, the tests `𝖡`) -/
theorem capOrd_core {G : FH.B.Graph} (hlab : ∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1) {b B : ℕ} (h0 : 0 < b) (hb : b ≤ B) {rk : FH.B.RankRule} (hrk : FH.B.RankOk b rk) {Q : Box} (hs : 0 ≤ Q.s) (hQ : Q.OnLattice)
    (hj : ∀ f : Face, f.temporal = true → ∃ j : ℤ, ∀ e ∈ G.crossing Q, G.face Q e = f → FH.B.baseOf Q (G.inner Q e) = j) {lam : Record} (hc : lam.caps.Perm (FH.B.capsOf rk Q G)) : CapOrd B Q lam := by
  intro T hT hf θ
  obtain ⟨h1, h2, h3⟩ := mem_all.1 hT
  have key := B4_core hlab hrk hQ hf (hj _ hf) (h1.trans (level_mono h0 hb hs)) (k := (T.k1, T.k2)) h2 h3 θ
  simp only at key
  set S := (G.crossing Q).filter fun e => G.face Q e = T.f ∧ G.site2 Q e ∈ (⟨T.f, T.j, T.k1, T.k2⟩ : Tile).region Q with hS
  -- sums over the caps of the tile are sums over `S`
  have conv : ∀ q : ℝ → Bool, sumDn ((capsOn Q lam T).filter fun a => q a.t) = ∑ e ∈ S.filter (fun e => q (G.capNode Q e (rk Q G e)).time = true), G.sne Q e := by
    intro q
    rw [capsOn_eq, List.filter_filter]
    have e1 : sumDn (lam.caps.filter fun a => q a.t && decide (a.f = T.f ∧ a.foot ∈ T.region Q)) = sumDn ((FH.B.capsOf rk Q G).filter fun a => q a.t && decide (a.f = T.f ∧ a.foot ∈ T.region Q)) := ((hc.filter _).map _).sum_eq
    rw [e1]
    unfold FH.B.capsOf sumDn
    rw [List.filter_map, List.map_map, ← List.sum_toFinset _ ((Finset.sort_nodup _ _).filter _)]
    refine Finset.sum_congr ?_ fun e he => ?_
    · ext e
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, Finset.mem_filter, hS, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      have t1 : (G.capAct Q e (rk Q G e)).t = (G.capNode Q e (rk Q G e)).time := rfl
      have f1 : (G.capAct Q e (rk Q G e)).f = G.face Q e := rfl
      rw [t1, f1]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨⟨a, c, ?_⟩, b⟩
        have ft : (G.capAct Q e (rk Q G e)).foot = G.site2 Q e := by
          show faceFoot (G.face Q e) _ _ = _; rw [c]; cases h : T.f <;> rw [h] at hf <;> first | (exact absurd hf (by decide)) | rfl
        rw [ft] at d; exact d
      · rintro ⟨⟨a, c, d⟩, b⟩
        refine ⟨a, b, c, ?_⟩
        have ft : (G.capAct Q e (rk Q G e)).foot = G.site2 Q e := by
          show faceFoot (G.face Q e) _ _ = _; rw [c]; cases h : T.f <;> rw [h] at hf <;> first | (exact absurd hf (by decide)) | rfl
        rw [ft]; exact d
    · have hm : e ∈ G.crossing Q := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
      exact (FH.B.capLetters_spec Q.ph.rev (G.sne Q e) (G.pe e) (sne_lab hlab hm)).1
  have c0 := conv fun _ => true
  rw [List.filter_true, Finset.filter_true_of_mem fun _ _ => rfl] at c0
  rw [conv fun t => decide (t < θ), conv fun t => decide (θ ≤ t), c0]
  simpa only [decide_eq_true_eq] using key

/-! ## Bases on a time face -/
/-- the outer end on a time face -/
theorem out_time {Q : Box} {v : FH.B.Node} (hv : ¬ v.In Q) {f : Face} (hf : f.temporal = true) (h : FH.B.faceOut Q v = f) : (f = .tlo ∧ v.time ≤ Q.t0) ∨ (f = .thi ∧ Q.t1 ≤ v.time) := by
  unfold FH.B.faceOut at h
  split at h; · subst h; cases hf
  split at h; · subst h; cases hf
  split at h; · subst h; cases hf
  split at h; · subst h; cases hf
  next h1 h2 h3 h4 =>
  split at h
  · next h5 => exact Or.inl ⟨h.symm, h5⟩
  · next h5 =>
    refine Or.inr ⟨h.symm, ?_⟩
    simp only [FH.B.Beyond, not_lt, not_le] at h1 h2 h3 h4 h5
    by_contra c
    exact hv ⟨by simp only [Box.sites, Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3, h4⟩, h5, not_le.1 c⟩
/-- **B.3(3)**: both original ends in one unit interval, present ends related to them by `EndOk`: the base of the inner end is the first integer inside -/
theorem base_one {Q : Box} (hx : FH.B.Excl Q) (hl : 1 < Q.len) {v w : FH.B.Node} {p q : FH.B.End} {J : ℤ} (hi : FH.B.EndOk v p) (ho : FH.B.EndOk w q) (p1 : (J : ℝ) ≤ p.t) (p2 : p.t ≤ J + 1) (q1 : (J : ℝ) ≤ q.t) (q2 : q.t ≤ J + 1)
    (ps : p.stat = true → ∃ j : ℤ, p.t = j) (qs : q.stat = true → ∃ j : ℤ, q.t = j) (hin : v.In Q) : (Q.t1 ≤ w.time → FH.B.baseOf Q v = ⌊Q.t1⌋) ∧ (w.time ≤ Q.t0 → FH.B.baseOf Q v = ⌈Q.t0⌉) := by
  have x0 : ∀ j : ℤ, η < |Q.t0 - j| := fun j => (hx j).1
  have x1 : ∀ j : ℤ, η < |Q.t1 - j| := fun j => (hx j).2
  have e0 := FH.B.eta_pos
  have hB := (FH.B.B_3_2 hx hl hi hin).1
  have bv := (FH.B.base_hull (Q := Q) hi p1 p2 ps).1
  have bw := FH.B.base_hull (Q := Q) ho q1 q2 qs
  have wt : (J : ℝ) - η / 2 ≤ w.time ∧ w.time ≤ J + 1 + η / 2 := by
    rcases bw.2 with h | h
    · rw [h]; constructor <;> linarith
    · have := abs_le.1 h
      rcases bw.1 with h' | h' <;> rw [h'] at this <;> push_cast at this <;> constructor <;> linarith [this.1, this.2]
  constructor
  · intro h
    have h1 : Q.t1 < J + 1 := by
      by_contra hc
      have := x1 (J + 1); push_cast at this
      rw [abs_of_nonneg (by linarith)] at this; linarith [wt.2]
    rcases bv with h' | h'
    · rw [h']; have := hB.2; rw [h'] at this; exact (Int.floor_eq_iff.2 ⟨by linarith, h1⟩).symm
    · have := hB.2; rw [h'] at this; push_cast at this; linarith
  · intro h
    have h1 : (J : ℝ) < Q.t0 := by
      by_contra hc
      have := x0 J
      rw [abs_of_nonpos (by linarith)] at this; linarith [wt.1]
    rcases bv with h' | h'
    · have := hB.1; rw [h'] at this; linarith
    · rw [h']; have := hB.1; rw [h'] at this; push_cast at this
      exact (Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩).symm
/-- from the two bounds to one base for the face -/
theorem face_base {G : FH.B.Graph} {Q : Box} (h : ∀ e ∈ G.crossing Q, (Q.t1 ≤ (G.outer Q e).time → FH.B.baseOf Q (G.inner Q e) = ⌊Q.t1⌋) ∧ ((G.outer Q e).time ≤ Q.t0 → FH.B.baseOf Q (G.inner Q e) = ⌈Q.t0⌉)) (f : Face) (hf : f.temporal = true) :
    ∃ j : ℤ, ∀ e ∈ G.crossing Q, G.face Q e = f → FH.B.baseOf Q (G.inner Q e) = j := by
  refine ⟨if f = .thi then ⌊Q.t1⌋ else ⌈Q.t0⌉, fun e he hfe => ?_⟩
  rcases out_time (FH.B.innerB_spec he).2.2 hf hfe with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · simpa using (h e he).2 h'
  · simpa using (h e he).1 h'
/-- **graphs of Part B** (any sequence of cuts: `FH.B.recut_ok` keeps `GraphOk`) -/
theorem capOrd_B {R : FH.B.Node → Prop} {G : FH.B.Graph} (hG : FH.B.GraphOk R G) {b B : ℕ} (h0 : 0 < b) (hb : b ≤ B) {rk : FH.B.RankRule} (hrk : FH.B.RankOk b rk) {Q : Box} (hs : 0 ≤ Q.s) (hQ : Q.OnLattice) (hx : FH.B.Excl Q)
    (hl : 1 < Q.len) {lam : Record} (hc : lam.caps.Perm (FH.B.capsOf rk Q G)) : CapOrd B Q lam := by
  refine capOrd_core hG.lab h0 hb hrk hs hQ (face_base fun e he => ?_) hc
  obtain ⟨a, c⟩ := FH.B.innerB_spec he
  have hk : FH.B.EdgeKind (G.end₀ e (G.innerB Q e)) (G.end₀ e (!G.innerB Q e)) ∨ FH.B.EdgeKind (G.end₀ e (!G.innerB Q e)) (G.end₀ e (G.innerB Q e)) := by
    have := hG.kind e a
    cases G.innerB Q e
    · exact Or.inl this
    · exact Or.inr this
  have hi := hG.hist e a (G.innerB Q e); have ho := hG.hist e a (!G.innerB Q e)
  rcases hk with hk | hk
  · obtain ⟨J, p1, p2, q1, q2, ps, qs⟩ := FH.B.kind_hull hk; exact base_one hx hl hi ho p1 p2 q1 q2 ps qs c.1
  · obtain ⟨J, q1, q2, p1, p2, qs, ps⟩ := FH.B.kind_hull hk; exact base_one hx hl hi ho p1 p2 q1 q2 ps qs c.1

/-! ## Graphs of Parts F, G -/
open FH.W (nB toB rkF cross_iff node_tl node_hd nB_In)
/-- original end of Part F as an original end of Part B: a station, unless it is an uncut physical node or a cap of a physical one -/
def en (v : FH.Node) (o : Site × ℝ) : FH.B.End := ⟨o.1, o.2, match v with | .station .. => true | .phys _ _ _ _ _ none => false | .phys _ _ _ _ _ (some _) => decide (∃ j : ℤ, o.2 = j)⟩
theorem en_ok {v : FH.Node} {o : Site × ℝ} (hs : v.site = o.1) (h : FH.U.EndH v o) (hb : ∀ x u a a' s j, v = .phys x u a a' s (some j) → |u - (j : ℝ)| ≤ η / 2) : FH.B.EndOk (nB v) (en v o) := by
  cases v with
  | station x j => exact ⟨hs, rfl, h⟩
  | phys x u a a' s b =>
    cases b with
    | none => exact ⟨hs, rfl, h⟩
    | some j =>
      refine ⟨hs, hb _ _ _ _ _ _ rfl, ?_⟩
      show if decide (∃ j : ℤ, o.2 = j) = true then o.2 = j else j = ⌊o.2⌋ ∨ j = ⌈o.2⌉
      by_cases c : ∃ j : ℤ, o.2 = j
      · obtain ⟨i, hi⟩ := c
        have h' : j = ⌊o.2⌋ ∨ j = ⌈o.2⌉ := h
        have : j = i := by rw [hi, Int.floor_intCast, Int.ceil_intCast] at h'; exact h'.elim id id
        rw [if_pos (by simpa using ⟨i, hi⟩), this]; exact hi
      · rw [if_neg (by simpa using c)]; exact h
theorem en_stat {v : FH.Node} {o : Site × ℝ} (h : FH.U.EndH v o) : (en v o).stat = true → ∃ j : ℤ, (en v o).t = j := by
  cases v with
  | station x j => exact fun _ => ⟨j, h⟩
  | phys x u a a' s b =>
    cases b with
    | none => intro h'; cases h'
    | some j => intro h'; simpa [en] using h'
theorem hullF {p q : Site × ℝ} (h : FH.EdgeKind p q) : ∃ J : ℤ, ((J : ℝ) ≤ p.2 ∧ p.2 ≤ J + 1) ∧ (J : ℝ) ≤ q.2 ∧ q.2 ≤ J + 1 := by
  have spoke : ∀ x y : ℝ, (x = ⌊y⌋ ∨ x = ⌈y⌉) → ∃ J : ℤ, ((J : ℝ) ≤ x ∧ x ≤ J + 1) ∧ (J : ℝ) ≤ y ∧ y ≤ J + 1 := fun x y h => by
    rcases h with rfl | rfl
    · have := Int.floor_le y; have := Int.lt_floor_add_one y; exact ⟨⌊y⌋, ⟨le_rfl, by linarith⟩, by linarith, by linarith⟩
    · have := Int.le_ceil y; have := Int.ceil_lt_add_one y; exact ⟨⌈y⌉ - 1, by push_cast; constructor <;> constructor <;> linarith⟩
  rcases h with ⟨-, e, j, hj⟩ | ⟨-, j, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨-, h | h⟩
  · exact ⟨j, by rw [← e, hj]; constructor <;> constructor <;> linarith⟩
  · exact ⟨j, by rw [a, b]; constructor <;> constructor <;> linarith⟩
  · exact ⟨j, by rw [a, b]; constructor <;> constructor <;> linarith⟩
  · exact spoke _ _ h
  · obtain ⟨J, a, b⟩ := spoke _ _ h; exact ⟨J, b, a⟩
theorem base_eqF (Q : Box) (v : FH.Node) : FH.baseOf Q v = FH.B.baseOf Q (nB v) := by
  cases v with
  | station x j => rfl
  | phys x u a a' s b =>
    cases b with
    | some j => rfl
    | none =>
      unfold FH.baseOf FH.B.baseOf nB FH.B.inT
      simp only [FH.Node.base?, FH.Node.time]
      congr
theorem face_eqF (Q : Box) (v : FH.Node) (h : (nB v).time ≤ Q.t0 ∨ Q.t1 ≤ (nB v).time ∨ True) : FH.faceOut Q v = FH.B.faceOut Q (nB v) := by
  have s : (nB v).site = v.site := by cases v <;> rfl
  have t : (nB v).time = v.time := by cases v <;> rfl
  unfold FH.faceOut FH.B.faceOut FH.B.Beyond; simp only [s, t]
/-- the caps of Part F are the caps of Part B -/
theorem capAct_eq (rk₀ : FH.B.RankRule) (Q : Box) (G : FH.Graph) (e : Fin G.E) (he : FH.Crossing Q G e) : FH.capOf (rkF rk₀) Q G e = (toB G).capAct Q e (rk₀ Q (toB G) e) := by
  have n1 : (toB G).ne e = (G.edge e).ne := by simp [toB]
  have n2 : (toB G).pe e = (G.edge e).pe := by simp [toB]
  have I : (toB G).Inner Q e true ↔ (G.node (G.edge e).hd).In Q := by
    unfold FH.B.Graph.Inner FH.B.Graph.end_
    simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, node_tl, node_hd, nB_In]
    unfold FH.Crossing at he; tauto
  have s : ∀ v : FH.Node, (nB v).site = v.site := fun v => by cases v <;> rfl
  unfold FH.capOf FH.B.Graph.capAct FH.B.Graph.face FH.B.Graph.inner FH.B.Graph.outer FH.B.Graph.sne FH.B.Graph.innerB FH.B.Graph.end_
  by_cases c : (G.node (G.edge e).hd).In Q
  · simp only [if_pos (I.2 c), if_pos c, Bool.not_true, if_true, Bool.false_eq_true, if_false, node_tl, node_hd, n1, n2, s, ← base_eqF, ← face_eqF Q _ (Or.inr (Or.inr trivial))]; rfl
  · simp only [if_neg (fun h => c (I.1 h)), if_neg c, Bool.not_false, if_true, Bool.false_eq_true, if_false, node_tl, node_hd, n1, n2, s, ← base_eqF, ← face_eqF Q _ (Or.inr (Or.inr trivial))]; rfl
theorem caps_eqF (rk₀ : FH.B.RankRule) (Q : Box) (G : FH.Graph) : (FH.capsOf (rkF rk₀) Q G).Perm (FH.B.capsOf rk₀ Q (toB G)) := by
  unfold FH.capsOf FH.B.capsOf
  have h : (((List.finRange G.E).filter fun e => decide (FH.Crossing Q G e)).map (fun e : Fin G.E => (e : ℕ))).Perm (((toB G).crossing Q).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).filter _).map Fin.val_injective) (Finset.sort_nodup _ _)).2 fun n => ?_
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_sort]
    constructor
    · rintro ⟨e, he, rfl⟩; exact (cross_iff Q G e).2 he
    · intro hn
      have hl : n < G.E := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
      exact ⟨⟨n, hl⟩, (cross_iff Q G ⟨n, hl⟩).1 hn, rfl⟩
  have := h.map fun e => (toB G).capAct Q e (rk₀ Q (toB G) e)
  rw [List.map_map] at this
  refine List.Perm.trans (List.Perm.of_eq (List.map_congr_left fun e he => ?_)) this
  exact capAct_eq rk₀ Q G e (by simpa using (List.mem_filter.1 he).2)
/-- **graphs of Part F** -/
theorem capOrd_F {Q₀ : Box} {G : FH.Graph} (hG : FH.U.GraphOk Q₀ G) {b B : ℕ} (h0 : 0 < b) (hb : b ≤ B) {rk₀ : FH.B.RankRule} (hrk : FH.B.RankOk b rk₀) {Q : Box} (hs : 0 ≤ Q.s) (hQ : Q.OnLattice) (hx : FH.B.Excl Q) (hl : 1 < Q.len)
    {lam : Record} (hc : lam.caps.Perm (FH.capsOf (rkF rk₀) Q G)) : CapOrd B Q lam := by
  have lab : ∀ e ∈ (toB G).E, (toB G).ne e = -1 ∨ (toB G).ne e = 0 ∨ (toB G).ne e = 1 := fun e he => by
    have h : e < G.E := Finset.mem_range.1 he
    have := hG.lab ⟨e, h⟩; simpa [toB, h] using this
  refine capOrd_core lab h0 hb hrk hs hQ (face_base fun n hn => ?_) (hc.trans (caps_eqF _ _ _))
  have hl' : n < G.E := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
  set e : Fin G.E := ⟨n, hl'⟩
  have he : n = (e : ℕ) := rfl
  obtain ⟨-, c⟩ := FH.B.innerB_spec hn
  obtain ⟨s1, s2, -, -⟩ := hG.ends e
  obtain ⟨h1, h2⟩ := hG.hist e
  have o1 := en_ok s1 h1 fun x u a a' s j h => hG.base _ x u a a' s j h
  have o2 := en_ok s2 h2 fun x u a a' s j h => hG.base _ x u a a' s j h
  obtain ⟨J, ⟨p1, p2⟩, q1, q2⟩ := hullF (hG.kind e)
  unfold FH.B.Graph.inner FH.B.Graph.outer
  cases hb' : (toB G).innerB Q n
  · rw [hb'] at c
    have c1 := c.1
    simp only [FH.B.Graph.end_, Bool.not_false, if_true, Bool.false_eq_true, if_false, he, node_tl, node_hd] at c1 ⊢
    exact base_one hx hl o1 o2 p1 p2 q1 q2 (en_stat h1) (en_stat h2) c1
  · rw [hb'] at c
    have c1 := c.1
    simp only [FH.B.Graph.end_, Bool.not_true, if_true, Bool.false_eq_true, if_false, he, node_tl, node_hd] at c1 ⊢
    exact base_one hx hl o2 o1 q1 q2 p1 p2 (en_stat h2) (en_stat h1) c1
/-- **the candidate record of a history of Part F** at every cube that passes the exclusion rule. So test 3 for `candRec` is test 3 without the new clause -/
theorem capOrd_candF (h : FH.MHist) {Q₀ : Box} (hG : FH.U.GraphOk Q₀ h.G) {b B : ℕ} (h0 : 0 < b) (hb : b ≤ B) {rk₀ : FH.B.RankRule} (hrk : FH.B.RankOk b rk₀) {Q : Box} (hs : 0 ≤ Q.s) (hQ : Q.OnLattice) (hx : FH.B.Excl Q) (hl : 1 < Q.len) :
    CapOrd B Q (FH.candRec (rkF rk₀) h Q) := by
  refine capOrd_F hG h0 hb hrk hs hQ hx hl (List.Perm.of_eq ?_)
  unfold Record.caps FH.candRec
  rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append, List.filter_eq_self.2]
  · intro a ha
    unfold FH.capsOf at ha
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha; simp [FH.capOf]
  · intro a ha
    unfold FH.halves at ha
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ha
    dsimp only at hi
    split at hi
    · split_ifs at hi <;> first | (rw [List.mem_singleton] at hi; subst hi; simp) | simp at hi
    · simp at hi
/-- **graphs of Part G** -/
theorem capOrd_candG [FHGR.U.Item3] (h : FHG.MHist) {Q₀ : Box} (hG : FHGR.U.GraphOk Q₀ h.G) {b B : ℕ} (h0 : 0 < b) (hb : b ≤ B) {rk₀ : FH.B.RankRule} (hrk : FH.B.RankOk b rk₀) {Q : Box} (hs : 0 ≤ Q.s) (hQ : Q.OnLattice) (hx : FH.B.Excl Q)
    (hl : 1 < Q.len) : CapOrd B Q (FHG.candRec (FH.T.pull (rkF rk₀)) h Q) := by
  rw [← FH.T.candRec_eq]
  exact capOrd_candF (FH.T.tH h) ((FH.T.U.graphOk_iff Q₀ h.G).1 hG) h0 hb hrk hs hQ hx hl
#print axioms capOrd_B
#print axioms capOrd_candF
#print axioms capOrd_candG
end FH.R7
