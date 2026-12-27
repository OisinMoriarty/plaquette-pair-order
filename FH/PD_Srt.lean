/-
FH.PD_Srt: the canonical (sorted) list of actions in `muB` is the list of free events and vertices in the order of time with the vertices expanded (`skt_ex`); the marks of `mkB` are the marks of the vertices (`unB_ex`). No axioms, no `sorry`.
-/
import FH.PD_Cmp
open MeasureTheory FH.AR FH.HI FH.PA FH.PB
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.PD
lemma perm_eq {α : Type} {r : α → α → Prop} (as : ∀ a b, r a b → r b a → a = b) : ∀ {l l' : List α}, l.Perm l' → l.Pairwise r → l'.Pairwise r → l = l'
  | [], l', h, _, _ => h.nil_eq
  | a :: l, [], h, _, _ => absurd h.symm.nil_eq (by simp)
  | a :: l, a' :: l', h, h1, h2 => by
    have p1 := List.pairwise_cons.1 h1; have p2 := List.pairwise_cons.1 h2
    have e : a = a' := by
      rcases List.mem_cons.1 (h.mem_iff.1 (List.mem_cons_self ..)) with e | m
      · exact e
      · rcases List.mem_cons.1 (h.mem_iff.2 (List.mem_cons_self ..)) with e | m'
        · exact e.symm
        · exact as _ _ (p1.1 _ m') (p2.1 _ m)
    subst e; rw [perm_eq as ((List.perm_cons a).1 h) p1.2 p2.2]
section gen
variable {It : Type}
abbrev Inc (l : List (ℝ × It)) : Prop := l.Pairwise fun a b => a.1 < b.1
lemma ins_inc {s : ℝ} {x : It} : ∀ {l : List (ℝ × It)}, Inc l → (∀ b ∈ l, b.1 ≠ s) → Inc (ins s x l)
  | [], _, _ => List.pairwise_singleton _ _
  | b :: l, h, hs => by
    have h' := List.pairwise_cons.1 h
    rw [ins]; split_ifs with c
    · refine List.pairwise_cons.2 ⟨fun a ha => ?_, ins_inc h'.2 fun a ha => hs a (List.mem_cons_of_mem _ ha)⟩
      rcases List.mem_cons.1 ((ins_perm s x l).mem_iff.1 ha) with rfl | ha
      · exact c
      · exact h'.1 a ha
    · have c' : s < b.1 := lt_of_le_of_ne (not_lt.1 c) (Ne.symm (hs b (List.mem_cons_self ..)))
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, h⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact c'
      · exact c'.trans (h'.1 a ha)
lemma mrg_inc {l : List (ℝ × It)} (hl : Inc l) : ∀ (M : ℕ) (u : Fin M → ℝ) (x : Fin M → It), StrictMono u → (∀ b ∈ l, ∀ i, b.1 ≠ u i) → Inc (mrg l M u x)
  | 0, _, _, _, _ => hl
  | M+1, u, x, hu, h => by
    have hu' : StrictMono (Fin.init u : Fin M → ℝ) := fun i j k => hu (Fin.castSucc_lt_castSucc_iff.2 k)
    refine ins_inc (mrg_inc hl M _ _ hu' fun b hb i => h b hb i.castSucc) fun b hb => ?_
    rcases List.mem_append.1 ((mrg_perm l M _ _).mem_iff.1 hb) with hb | hb
    · exact h b hb _
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb; exact (hu (Fin.castSucc_lt_last j)).ne
lemma lst_inc {n : ℕ} {u : Fin n → ℝ} (hu : StrictMono u) (x : Fin n → It) : Inc (lst u x) := by
  unfold Inc lst; rw [List.pairwise_ofFn]; exact fun i j h => hu h
/-- two lists with increasing times and the same elements are equal -/
lemma inc_eq {l l' : List (ℝ × It)} (h : l.Perm l') (hl : Inc l) (hl' : Inc l') : l = l' :=
  perm_eq (fun a b (h1 : a.1 < b.1) h2 => absurd (h1.trans h2) (lt_irrefl _)) h hl hl'
end gen
section
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d]
local notation "𝐘" => Ysy b ε hor d
/-- expansion of one item -/
def ex1 : ℝ × ItY b ε hor (d := d) → List (ℝ × Ac d) | (r, .inl e) => [(r, .inl e)] | (s, .inr v) => mb b ε hor v s
lemma exL_eq : ∀ M : List (ℝ × ItY b ε hor (d := d)), exL b ε hor M = M.flatMap (ex1 b ε hor)
  | [] => rfl
  | (r, .inl e) :: M => by rw [exL, List.flatMap_cons, exL_eq M]; rfl
  | (s, .inr v) :: M => by rw [exL, List.flatMap_cons, exL_eq M]; rfl
lemma mem_mb {v : (𝐘).V} {s : ℝ} {a : ℝ × Ac d} : a ∈ mb b ε hor v s ↔ ∃ x ∈ (𝐘).X v.1, a = (s, mkA b ε hor v x) := by
  unfold mb; rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, Finset.mem_toList.1 ((List.mergeSort_perm _ _).mem_iff.1 hx), rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, (List.mergeSort_perm _ _).mem_iff.2 (Finset.mem_toList.2 hx), rfl⟩
lemma ex1_t {p : ℝ × ItY b ε hor (d := d)} {a : ℝ × Ac d} (h : a ∈ ex1 b ε hor p) : a.1 = p.1 := by
  obtain ⟨s, e | v⟩ := p
  · rw [List.mem_singleton.1 h]
  · obtain ⟨x, -, rfl⟩ := (mem_mb b ε hor).1 h; rfl
omit [NeZero d] in
lemma key_inj [NeZero d] : Function.Injective (key : ℝ × Ac d → ℝ ×ₗ ℕ) := fun a a' h => by
  have h := toLex.injective h
  exact Prod.ext (Prod.ext_iff.1 h).1 (Encodable.encode_injective (Prod.ext_iff.1 h).2)
lemma mkA_inj (v : (𝐘).V) : Function.Injective (mkA b ε hor v) := fun x x' h => by
  unfold mkA at h; simp only [Sum.inr.injEq, Prod.mk.injEq, List.cons.injEq] at h; exact h.1.1.1
/-- the order and disjointness relation between two actions of the list -/
def Rl' (a a' : ℝ × Ac d) : Prop := key a < key a' ∧ (a.1 = a'.1 → ∀ x, tch a.2 x → tch a'.2 x → False)
lemma tch_mkA (v : (𝐘).V) (x z : Pl d) : tch (mkA b ε hor v x) z ↔ x = z := by unfold tch; rw [tu_mkA]; split_ifs with h <;> simp [h]
lemma mb_pw (v : (𝐘).V) (s : ℝ) : (mb b ε hor v s).Pairwise Rl' := by
  unfold mb; rw [List.pairwise_map]
  set xs := (((𝐘).X v.1).toList : List (Pl d)).mergeSort fun x x' => decide (key (s, mkA b ε hor v x) ≤ key (s, mkA b ε hor v x'))
  have nd : xs.Pairwise (· ≠ ·) := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  have so : xs.Pairwise fun x x' => decide (key (s, mkA b ε hor v x) ≤ key (s, mkA b ε hor v x')) = true :=
    List.sorted_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  refine (nd.and so).imp fun {x x'} h => ⟨lt_of_le_of_ne (of_decide_eq_true h.2) fun e => h.1 (mkA_inj b ε hor v (Prod.ext_iff.1 (key_inj e)).2), fun _ z h1 h2 => h.1 ?_⟩
  exact ((tch_mkA b ε hor v x z).1 h1).trans ((tch_mkA b ε hor v x' z).1 h2).symm
lemma exL_pw {M : List (ℝ × ItY b ε hor (d := d))} (h : Inc M) : (exL b ε hor M).Pairwise Rl' := by
  induction M with
  | nil => exact List.Pairwise.nil
  | cons p M ih =>
    have h' := List.pairwise_cons.1 h
    rw [exL_eq, List.flatMap_cons, ← exL_eq, List.pairwise_append]
    refine ⟨?_, ih h'.2, fun a ha a' ha' => ?_⟩
    · obtain ⟨s, e | v⟩ := p
      · exact List.pairwise_singleton _ _
      · exact mb_pw b ε hor v s
    · rw [exL_eq] at ha'; obtain ⟨q, hq, ha'⟩ := List.mem_flatMap.1 ha'
      have lt : a.1 < a'.1 := by rw [ex1_t b ε hor ha, ex1_t b ε hor ha']; exact h'.1 q hq
      exact ⟨Prod.Lex.toLex_lt_toLex.2 (.inl lt), fun e => absurd e lt.ne⟩
lemma skt_pw (l : List (ℝ × Ac d)) : (skt l).Pairwise fun a a' => key a ≤ key a' := by
  unfold skt
  refine (List.sorted_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) l).imp fun h => of_decide_eq_true h
  · simp only [decide_eq_true_eq] at *; exact h1.trans h2
  · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
/-- **the canonical list** -/
theorem skt_ex {M : List (ℝ × ItY b ε hor (d := d))} (h : Inc M) {l : List (ℝ × Ac d)} (hp : l.Perm (exL b ε hor M)) : skt l = exL b ε hor M := by
  have p : (skt l).Perm (exL b ε hor M) := (List.mergeSort_perm _ _).trans hp
  exact perm_eq (fun a a' h1 h2 => key_inj (le_antisymm h1 h2)) p (skt_pw l) ((exL_pw b ε hor h).imp fun h => h.1.le)
variable (J : ℕ) [NeZero J]
lemma un_mem (θ : (𝐘).Ω × Bool) (x : Pl d) (u) (a a' : Letter) (s : ℤ) : MkB.un x u a a' s ∈ mkB b ε hor d J θ ↔ ∃ k, x ∈ (𝐘).X (θ.1.1.2.1 k).1 ∧ u.1 = θ.1.2 k ∧ a = b.prox ((θ.1.1.2.1 k).2.1 x) ∧ a' = b.prox ((θ.1.1.2.1 k).2.2 x) ∧ s = Lt.src (θ.1.1.2.1 k).1 := by
  classical
  unfold mkB; dsimp only
  rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro (⟨k, -, h⟩ | ⟨c, -, h⟩)
    · split_ifs at h with h0
      · obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.1 h
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at h
        rcases h with ((h | h) | h) | h
        · rw [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · rw [MkB.un.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            exact ⟨k, hz, rfl, rfl, rfl, rfl⟩
          · cases h
        · simp at h
        · split_ifs at h <;> simp at h
        · simp at h
      · simp at h
    · split_ifs at h <;> simp at h
  · rintro ⟨k, hx, h1, rfl, rfl, rfl⟩
    refine .inl ⟨k, Finset.mem_univ _, ?_⟩
    have h0 : 0 < θ.1.2 k ∧ θ.1.2 k < J := h1 ▸ u.2
    rw [dif_pos h0]
    refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
    have : u = ⟨θ.1.2 k, h0⟩ := Subtype.ext h1
    subst this
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
/-- **the marks of `mkB` are the marks of the vertices** -/
theorem unB_ex (ω : (𝐘).Ω) (χ : Bool) (hω : ω.2 ∈ Simp ω.1.1 J) : (unB (mkB b ε hor d J (ω, χ))).Perm (exL b ε hor (lst ω.2 fun k => .inr (ω.1.2.1 k))) := by
  classical
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun a => ?_
  · unfold unB
    refine List.Nodup.filterMap (fun z z' c h h' => ?_) (Finset.nodup_toList _)
    cases z <;> simp only [MkB.act, Option.mem_def, reduceCtorEq] at h
    cases z' <;> simp only [MkB.act, Option.mem_def, reduceCtorEq] at h'
    rw [← h'] at h
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, List.cons.injEq] at h
    obtain ⟨h1, ⟨⟨h2, h3, h4⟩, -⟩, h5, -⟩ := h
    rw [MkB.un.injEq]; exact ⟨h2, Subtype.ext h1, h3, h4, h5⟩
  · exact (exL_pw b ε hor (lst_inc hω.2 _)).imp fun h e => absurd h.1 (by rw [e]; exact lt_irrefl _)
  · unfold unB; rw [List.mem_filterMap, exL_eq, List.mem_flatMap]
    constructor
    · rintro ⟨z, hz, h⟩
      cases z <;> simp only [MkB.act, reduceCtorEq] at h
      rename_i x u p p' s
      obtain ⟨k, hx, h1, rfl, rfl, rfl⟩ := (un_mem b ε hor J (ω, χ) x u _ _ _).1 (Finset.mem_toList.1 hz)
      refine ⟨(ω.2 k, .inr (ω.1.2.1 k)), List.mem_ofFn.2 ⟨k, rfl⟩, (mem_mb b ε hor).2 ⟨x, hx, ?_⟩⟩
      rw [← Option.some.inj h, h1]; rfl
    · rintro ⟨p, hp, ha⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨x, hx, rfl⟩ := (mem_mb b ε hor).1 ha
      exact ⟨.un x ⟨ω.2 k, hω.1 k⟩ _ _ _, Finset.mem_toList.2 ((un_mem b ε hor J (ω, χ) x _ _ _ _).2 ⟨k, hx, rfl, rfl, rfl, rfl⟩), rfl⟩
end
end FH.PD
#print axioms FH.PD.skt_ex
#print axioms FH.PD.unB_ex
