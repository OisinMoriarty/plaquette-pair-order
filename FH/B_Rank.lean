/-
FH.B_Rank: the rank rule of B.D3 exists (`RankOk` is satisfiable), and Lemma B.4 for the actual caps of a cut: links the slots
(B3), the bases (B.3(3)), the rank rule and the tiles. 
-/
import FH.B_Graph
namespace FH.B
open FH FH.Fin
open Classical

/-- edges in the subtree of tile `(j,k)`: crossing edges of the face whose inner site lies on the tile -/
theorem capTree_mem {G : Graph} {Q : Box} (hQ : Q.OnLattice) (f : Face) : ∀ (m j : ℕ) (k : ℕ × ℕ) (e : ℕ),
    e ∈ (capTree G Q f m j k).caps ↔ e ∈ G.crossing Q ∧ G.face Q e = f ∧ G.site2 Q e ∈ (⟨f, j, k.1, k.2⟩ : Tile).region Q
  | 0, j, k, e => by
    simp only [capTree, CapTree.caps, Finset.mem_sort, Finset.mem_filter]
  | m + 1, j, k, e => by
    simp only [capTree]
    rw [CapTree.mem_node]
    simp only [capTree_mem hQ f m (j + 1)]
    rw [(kids_partition hQ f j k).1, Set.mem_iUnion]
    constructor
    · rintro ⟨i, a, b, c⟩; exact ⟨a, b, i, c⟩
    · rintro ⟨a, b, i, c⟩; exact ⟨i, a, b, c⟩

theorem capTree_dis {G : Graph} {Q : Box} (hQ : Q.OnLattice) (f : Face) : ∀ (m j : ℕ) (k : ℕ × ℕ), (capTree G Q f m j k).Dis
  | 0, _, _ => .leaf _
  | m + 1, j, k => .node _ (fun i => capTree_dis hQ f m (j + 1) _) fun i i' hne a h1 h2 =>
      Set.disjoint_left.1 ((kids_partition hQ f j k).2 i i' hne) ((capTree_mem hQ f m _ _ a).1 h1).2.2
        ((capTree_mem hQ f m _ _ a).1 h2).2.2

/-- the subtree of a tile of level `i ≤ m` below the root -/
theorem capTree_sub (G : Graph) (Q : Box) (f : Face) (m : ℕ) : ∀ (i : ℕ), i ≤ m → ∀ k : ℕ × ℕ, k.1 < 2 ^ i → k.2 < 2 ^ i →
    Fin.Sub (capTree G Q f (m - i) i k) (capTree G Q f m 0 (0, 0)) := by
  -- transitivity, and one step down
  have tr : ∀ {a b c : CapTree ℕ}, Fin.Sub a b → Fin.Sub b c → Fin.Sub a c := by
    intro a b c h1 h2
    induction h2 with
    | refl => exact h1
    | child c i _ ih => exact .child _ c i ih
  intro i
  induction i with
  | zero =>
    intro _ k h1 h2
    have : k = (0, 0) := Prod.ext (by simpa using h1) (by simpa using h2)
    subst this; exact .refl _
  | succ i ih =>
    intro hi k h1 h2
    obtain ⟨c, hc⟩ := kid_surj k
    have h3 := ih (by omega) (k.1 / 2, k.2 / 2) (by rw [pow_succ] at h1; simp only; omega) (by rw [pow_succ] at h2; simp only; omega)
    refine tr ?_ h3
    have e : m - i = (m - (i + 1)) + 1 := by omega
    rw [e]
    refine .child _ _ c ?_
    rw [hc]; exact .refl _

theorem Ranked_perm {v : ℕ → ℤ} {t : CapTree ℕ} {p r : List ℕ} (h : Ranked v t p r) : (p ++ r).Perm t.caps := by
  induction h with
  | leaf l p r h1 _ _ => exact h1
  | node c ps rs used rest q r hc hdis hsplit _ _ hu hre hmem ih =>
    rw [List.perm_iff_count]
    intro a
    have z : ∀ i, a ∉ (c i).caps → List.count a (ps i) = 0 ∧ List.count a (c i).caps = 0 := fun i hi =>
      ⟨List.count_eq_zero.2 fun h => hi ((hc i).good.2.2 a (by simp [h])), List.count_eq_zero.2 hi⟩
    have w : ∀ i, a ∈ (c i).caps → List.count a (ps i) + List.count a q + List.count a r = List.count a (c i).caps := by
      intro i hi
      have h1 := (List.perm_iff_count.1 (ih i)) a
      rw [hsplit i, ← hu i, ← hre i, List.count_append, List.count_append, List.count_filter (by simpa using hi),
        List.count_filter (by simpa using hi)] at h1
      omega
    simp only [CapTree.caps, List.count_append]
    by_cases ha : ∃ i, a ∈ (c i).caps
    · obtain ⟨i, hi⟩ := ha
      have h1 := w i hi
      have h2 : ∀ j, j ≠ i → List.count a (ps j) = 0 ∧ List.count a (c j).caps = 0 := fun j hj =>
        z j fun h => hdis j i hj a h hi
      fin_cases i
      · have := h2 1 (by decide); have := h2 2 (by decide); have := h2 3 (by decide); simp only [Fin.zero_eta] at h1; omega
      · have := h2 0 (by decide); have := h2 2 (by decide); have := h2 3 (by decide); simp only [Fin.mk_one] at h1; omega
      · have := h2 0 (by decide); have := h2 1 (by decide); have := h2 3 (by decide); simp only [Fin.reduceFinMk] at h1; omega
      · have := h2 0 (by decide); have := h2 1 (by decide); have := h2 2 (by decide); simp only [Fin.reduceFinMk] at h1; omega
    · have h1 : List.count a q = 0 ∧ List.count a r = 0 :=
        ⟨List.count_eq_zero.2 fun h => ha (hmem a (by simp [h])), List.count_eq_zero.2 fun h => ha (hmem a (by simp [h]))⟩
      push_neg at ha
      have := z 0 (ha 0); have := z 1 (ha 1); have := z 2 (ha 2); have := z 3 (ha 3)
      omega

theorem caps_nodup {G : Graph} {Q : Box} (hQ : Q.OnLattice) (f : Face) : ∀ (m j : ℕ) (k : ℕ × ℕ), (capTree G Q f m j k).caps.Nodup
  | 0, _, _ => Finset.sort_nodup _ _
  | m + 1, j, k => by
    have h := fun i => caps_nodup (G := G) hQ f m (j + 1) (kid k i)
    have d : ∀ i i' : Fin 4, i ≠ i' → List.Disjoint (capTree G Q f m (j + 1) (kid k i)).caps (capTree G Q f m (j + 1) (kid k i')).caps := by
      intro i i' hne a h1 h2
      exact Set.disjoint_left.1 ((kids_partition hQ f j k).2 i i' hne) ((capTree_mem hQ f m _ _ a).1 h1).2.2
        ((capTree_mem hQ f m _ _ a).1 h2).2.2
    simp only [capTree, CapTree.caps]
    refine List.Nodup.append (List.Nodup.append (List.Nodup.append (h 0) (h 1) (d 0 1 (by decide))) (h 2) ?_) (h 3) ?_
    · intro a h1 h2
      rcases List.mem_append.1 h1 with h1 | h1
      exacts [d 0 2 (by decide) h1 h2, d 1 2 (by decide) h1 h2]
    · intro a h1 h2
      rcases List.mem_append.1 h1 with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        exacts [d 0 3 (by decide) h1 h2, d 1 3 (by decide) h1 h2]
      · exact d 2 3 (by decide) h1 h2

/-- numbering a list without repetitions from 1 -/
theorem idx_lt {L : List ℕ} (hn : L.Nodup) : L.Pairwise fun a b => L.idxOf a + 1 < L.idxOf b + 1 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.idxOf_getElem hn, List.idxOf_getElem hn]; omega

/-- **A rank rule with the properties of B.D3 exists**, for every grain. -/
theorem rank_exists (B : ℕ) : ∃ rk, RankOk B rk := by
  -- an order for every face
  have key : ∀ (Q : Box) (G : Graph) (f : Face), ∃ L : List ℕ, L.Nodup ∧
      (∀ e, e ∈ L ↔ e ∈ G.crossing Q ∧ G.face Q e = f) ∧
      (f.temporal = false → L = ((G.crossing Q).filter fun e => G.face Q e = f).sort (· ≤ ·)) ∧
      (Q.OnLattice → (∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1) → f.temporal = true →
        ∃ p r, Ranked (G.sne Q) (capTree G Q f (lastLevel B Q.s) 0 (0, 0)) p r ∧ p ++ r = L) := by
    intro Q G f
    by_cases h : Q.OnLattice ∧ (∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1) ∧ f.temporal = true
    · obtain ⟨hQ, hl, hf⟩ := h
      obtain ⟨p, r, hr⟩ := exists_ranked (v := G.sne Q) (capTree_dis (G := G) hQ f (lastLevel B Q.s) 0 (0, 0)) (by
        intro a ha
        have := hl a (innerB_spec ((capTree_mem hQ f _ _ _ a).1 ha).1).1
        unfold Graph.sne; split <;> omega)
      have hall : ∀ e, e ∈ (capTree G Q f (lastLevel B Q.s) 0 (0, 0)).caps ↔ e ∈ G.crossing Q ∧ G.face Q e = f := by
        intro e
        rw [capTree_mem hQ]
        refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
        exact site_root f hf _ (innerB_spec h.1).2.1.1
      have hperm := Ranked_perm hr
      refine ⟨p ++ r, hperm.nodup_iff.2 (caps_nodup hQ f _ _ _), fun e => by rw [hperm.mem_iff, hall], ?_, fun _ _ _ => ⟨p, r, hr, rfl⟩⟩
      intro h; rw [hf] at h; simp at h
    · refine ⟨((G.crossing Q).filter fun e => G.face Q e = f).sort (· ≤ ·), Finset.sort_nodup _ _, fun e => by
        rw [Finset.mem_sort, Finset.mem_filter], fun _ => rfl, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose L h1 h2 h3 h4 using key
  let M : Box → Graph → List ℕ := fun Q G => L Q G .x1lo ++ (L Q G .x1hi ++ (L Q G .x2lo ++ (L Q G .x2hi ++ (L Q G .tlo ++ L Q G .thi))))
  have hM : ∀ Q G e, e ∈ M Q G ↔ e ∈ G.crossing Q := by
    intro Q G e
    simp only [M, List.mem_append, h2]
    constructor
    · rintro (h | h | h | h | h | h) <;> exact h.1
    · intro h; cases hf : G.face Q e <;> simp [h]
  have hdis : ∀ Q G f f' a, f ≠ f' → a ∈ L Q G f → a ∉ L Q G f' := fun Q G f f' a hne h h' =>
    hne (((h2 Q G f a).1 h).2.symm.trans ((h2 Q G f' a).1 h').2)
  have hord : ∀ Q G, (M Q G).Pairwise fun a b => faceIdx (G.face Q a) ≤ faceIdx (G.face Q b) ∧ a ≠ b := by
    intro Q G
    have self : ∀ f, (L Q G f).Pairwise fun a b => faceIdx (G.face Q a) ≤ faceIdx (G.face Q b) ∧ a ≠ b := fun f => by
      refine List.Pairwise.imp_of_mem ?_ (h1 Q G f)
      intro a b ha hb hab
      exact ⟨by rw [((h2 Q G f a).1 ha).2, ((h2 Q G f b).1 hb).2], hab⟩
    have cr : ∀ f f', faceIdx f < faceIdx f' → ∀ a ∈ L Q G f, ∀ b ∈ L Q G f',
        faceIdx (G.face Q a) ≤ faceIdx (G.face Q b) ∧ a ≠ b := fun f f' hlt a ha b hb =>
      ⟨by rw [((h2 Q G f a).1 ha).2, ((h2 Q G f' b).1 hb).2]; exact hlt.le,
        fun h => hdis Q G f f' a (by rintro rfl; omega) ha (h ▸ hb)⟩
    simp only [M, List.pairwise_append]
    refine ⟨self _, ⟨self _, ⟨self _, ⟨self _, ⟨self _, self _, cr _ _ (by decide)⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    · intro a ha b hb
      simp only [List.mem_append] at hb
      first
      | (rcases hb with hb | hb | hb | hb | hb <;> exact cr _ _ (by decide) a ha b hb)
      | (rcases hb with hb | hb | hb | hb <;> exact cr _ _ (by decide) a ha b hb)
      | (rcases hb with hb | hb | hb <;> exact cr _ _ (by decide) a ha b hb)
      | (rcases hb with hb | hb <;> exact cr _ _ (by decide) a ha b hb)
  have hnd : ∀ Q G, (M Q G).Nodup := fun Q G => (hord Q G).imp fun h => h.2
  have hlen : ∀ Q G, (M Q G).length = (G.crossing Q).card := by
    intro Q G
    rw [← List.toFinset_card_of_nodup (hnd Q G)]
    congr 1; ext e; rw [List.mem_toFinset, hM]
  have hsub : ∀ Q G f, (L Q G f).Sublist (M Q G) := by
    intro Q G f
    simp only [M]
    cases f
    · exact List.sublist_append_left _ _
    · exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    · exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
    · exact (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
    · exact ((((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
    · exact ((((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have hidx := fun Q G => idx_lt (hnd Q G)
  refine ⟨fun Q G e => (M Q G).idxOf e + 1, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro Q G
    refine ⟨fun e he => ?_, fun e he e' he' h => ?_, fun i hi => ?_⟩
    · have := List.idxOf_lt_length_iff.2 ((hM Q G e).2 (by simpa using he))
      rw [hlen] at this
      simp only [Set.mem_Icc]; omega
    · exact (List.idxOf_inj ((hM Q G e).2 (by simpa using he)) ((hM Q G e').2 (by simpa using he'))).1 (by simpa using h)
    · simp only [Set.mem_Icc] at hi
      have hl : i - 1 < (M Q G).length := by rw [hlen]; omega
      refine ⟨(M Q G)[i - 1], by simpa using (hM Q G _).1 (List.getElem_mem hl), ?_⟩
      simp only; rw [List.idxOf_getElem (hnd Q G)]; omega
  · intro Q G e he e' he' hlt
    by_contra hc
    have hne : e ≠ e' := by rintro rfl; omega
    have := ((hord Q G).and (hidx Q G)).imp (S := fun a b => (faceIdx (G.face Q a) ≤ faceIdx (G.face Q b) ∧
      (M Q G).idxOf a + 1 < (M Q G).idxOf b + 1) ∨ (faceIdx (G.face Q b) ≤ faceIdx (G.face Q a) ∧
      (M Q G).idxOf b + 1 < (M Q G).idxOf a + 1)) fun h => Or.inl ⟨h.1.1, h.2⟩
    have := this.forall (fun a b h => h.symm) ((hM Q G e).2 he) ((hM Q G e').2 he') hne
    omega
  · intro Q G e he e' he' hf ht hlt
    have hs := h3 Q G (G.face Q e) ht
    have p1 : (L Q G (G.face Q e)).Pairwise fun a b => a < b := by
      rw [hs]; exact Finset.sort_sorted_lt _
    have p2 := (hidx Q G).sublist (hsub Q G (G.face Q e))
    have := (p1.and p2).imp (S := fun a b => (a < b ∧ (M Q G).idxOf a + 1 < (M Q G).idxOf b + 1) ∨
      (b < a ∧ (M Q G).idxOf b + 1 < (M Q G).idxOf a + 1)) fun h => Or.inl h
    have := this.forall (fun a b h => h.symm) ((h2 Q G _ e).2 ⟨he, rfl⟩) ((h2 Q G _ e').2 ⟨he', hf.symm⟩) hlt.ne
    omega
  · intro Q G f hQ hl hf
    obtain ⟨p, r, a, b⟩ := h4 Q G f hQ hl hf
    exact ⟨p, r, a, by rw [b]; exact (hidx Q G).sublist (hsub Q G f)⟩

/-- under a rank rule the ranks of an accepted cut lie in `1,…,M_s` and are distinct -/
theorem rank_range {B : ℕ} {rk : RankRule} (h : RankOk B rk) {Q : Box} {G : Graph} (hM : (G.crossing Q).card ≤ Ms Q.s) :
    (∀ e ∈ G.crossing Q, 1 ≤ rk Q G e ∧ rk Q G e ≤ Ms Q.s) ∧
    ∀ e ∈ G.crossing Q, ∀ e' ∈ G.crossing Q, rk Q G e = rk Q G e' → e = e' :=
  ⟨fun e he => have := (h.bij Q G).mapsTo he; ⟨this.1, this.2.trans hM⟩,
    fun e he e' he' h' => (h.bij Q G).injOn he he' h'⟩

/-- **Lemma B.4 for the caps of a cut**, in time: `T = (f,i,k)` a dyadic tile of a time face `f`; `S` its crossing edges.
At every time `θ` the caps of `S` placed before `θ`, and those placed at or after `θ`, have net count at most
`|net_T| + 1`. All that is used: the rank rule, the slots (B3), and B.3(3) (one base per time face). -/
theorem B_4_graph {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {B : ℕ} {rk : RankRule} (hrk : RankOk B rk) {Q : Box}
    (hQ : Q.OnLattice) (hx : Excl Q) (hl : 1 < Q.len) {f : Face} (hf : f.temporal = true) {i : ℕ}
    (hi : i ≤ lastLevel B Q.s) {k : ℕ × ℕ} (h1 : k.1 < 2 ^ i) (h2 : k.2 < 2 ^ i) (θ : ℝ) :
    let S := (G.crossing Q).filter fun e => G.face Q e = f ∧ G.site2 Q e ∈ (⟨f, i, k.1, k.2⟩ : Tile).region Q
    let t := fun e => (G.capNode Q e (rk Q G e)).time
    |∑ e ∈ S.filter (fun e => t e < θ), G.sne Q e| ≤ |∑ e ∈ S, G.sne Q e| + 1 ∧
    |∑ e ∈ S.filter (fun e => θ ≤ t e), G.sne Q e| ≤ |∑ e ∈ S, G.sne Q e| + 1 := by
  intro S t
  obtain ⟨p, r, hR, hp⟩ := hrk.temp Q G f hQ hG.lab hf
  -- one base for the whole face
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ∀ e ∈ G.crossing Q, G.face Q e = f → baseOf Q (G.inner Q e) = j := by
    refine ⟨if f = .thi then ⌊Q.t1⌋ else ⌈Q.t0⌉, fun e he hfe => ?_⟩
    obtain ⟨a, c⟩ := innerB_spec he
    obtain ⟨⟨f₀, b1, b2⟩, b3, b4⟩ := B_3_3 hG hx hl a c
    have hb : Beyond Q (G.outer Q e) f := by
      have : Beyond Q (G.outer Q e) (faceOut Q (G.outer Q e)) := by
        unfold faceOut
        by_cases c1 : Beyond Q (G.outer Q e) .x1lo; · rw [if_pos c1]; exact c1
        rw [if_neg c1]
        by_cases c2 : Beyond Q (G.outer Q e) .x1hi; · rw [if_pos c2]; exact c2
        rw [if_neg c2]
        by_cases c3 : Beyond Q (G.outer Q e) .x2lo; · rw [if_pos c3]; exact c3
        rw [if_neg c3]
        by_cases c4 : Beyond Q (G.outer Q e) .x2hi; · rw [if_pos c4]; exact c4
        rw [if_neg c4]
        by_cases c5 : Beyond Q (G.outer Q e) .tlo; · rw [if_pos c5]; exact c5
        rw [if_neg c5]
        cases f₀ <;> first | exact b1 | contradiction
      rw [← hfe]; exact this
    cases f <;> simp [Face.temporal] at hf
    · simpa using b4 hb
    · simpa using b3 hb
  let s := capTree G Q f (lastLevel B Q.s - i) i k
  have hs : Fin.Sub s _ := capTree_sub G Q f (lastLevel B Q.s) i hi k h1 h2
  have hb := B_4_time hs hR Q j (rk Q G) hp θ
  simp only at hb
  have hmem : ∀ e, e ∈ s.caps ↔ e ∈ S := fun e => by
    rw [capTree_mem hQ]; simp only [S, Finset.mem_filter]
  have hnd : (p ++ r).Nodup := (Ranked_perm hR).nodup_iff.2 (caps_nodup hQ f _ _ _)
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
      exact ⟨⟨(Ranked_perm hR).mem_iff.2 (hs.caps_sub e ((hmem e).2 a)), a⟩, b⟩
  have ht : ∀ e ∈ S, t e = capTime Q j (rk Q G e) := fun e he => by
    have := Finset.mem_filter.1 he
    show capTime Q (baseOf Q (G.inner Q e)) _ = _
    rw [hj e this.1 this.2.1]
  have c0 := conv fun _ => true
  rw [List.filter_true, Finset.filter_true_of_mem fun _ _ => rfl] at c0
  rw [conv, conv, c0] at hb
  have e1 : S.filter (fun e => t e < θ) = S.filter fun e => decide (capTime Q j (rk Q G e) < θ) = true :=
    Finset.filter_congr fun e he => by rw [ht e he, decide_eq_true_eq]
  have e2 : S.filter (fun e => θ ≤ t e) = S.filter fun e => decide (θ ≤ capTime Q j (rk Q G e)) = true :=
    Finset.filter_congr fun e he => by rw [ht e he, decide_eq_true_eq]
  rw [e1, e2]; exact hb

#print axioms rank_exists
#print axioms B_4_graph
end FH.B
