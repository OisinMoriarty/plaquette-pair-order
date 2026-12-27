/-
FH.PD_Vto: failed labels along a list of free events and vertices (`mrun_stk`: they are the labels `stk` of the configuration), the conditions `VM` and `Vet` of FH.PD_Cmp in terms of the configuration (`VM_of`, `Vet_iff`), and the veto of FH.PA_F0 on a history whose marks are the marks of the configuration (`veto_iff`): "no free event touches a failed site, and the word at time 0 has the proxy `e` at the sites failed at time 0". No axioms, no `sorry`.
-/
import FH.PD_Srt
open MeasureTheory FH.AR FH.HI FH.PA FH.PB
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.PD
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
/-- the last vertex at `x` among the first `m` -/
lemma stk_ch {n : ℕ} (v : Fin n → Y.V) (η : S → Option Y.Λ) (x : S) : ∀ m : ℕ, (∃ k : Fin n, (k:ℕ) < m ∧ x ∈ Y.X (v k).1 ∧ (∀ k' : Fin n, (k':ℕ) < m → x ∈ Y.X (v k').1 → k' ≤ k) ∧ stk v η m x = mask ((v k).2.2 x)) ∨
    ((∀ k : Fin n, (k:ℕ) < m → x ∉ Y.X (v k).1) ∧ stk v η m x = η x)
  | 0 => .inr ⟨fun k h => absurd h (Nat.not_lt_zero _), rfl⟩
  | m+1 => by
    by_cases h : m < n
    · by_cases hx : x ∈ Y.X (v ⟨m, h⟩).1
      · refine .inl ⟨⟨m, h⟩, Nat.lt_succ_self m, hx, fun k' h' _ => Fin.le_def.2 (Nat.lt_succ_iff.1 h'), ?_⟩
        show (if h : m < n then _ else _) = _; rw [dif_pos h, if_pos hx]
      · have e : stk v η (m+1) x = stk v η m x := by show (if h : m < n then _ else _) = _; rw [dif_pos h, if_neg hx]
        have lt : ∀ k : Fin n, (k:ℕ) < m+1 → x ∈ Y.X (v k).1 → (k:ℕ) < m := fun k hk hxk => lt_of_le_of_ne (Nat.lt_succ_iff.1 hk) fun q => hx (by rwa [show k = ⟨m, h⟩ from Fin.ext q] at hxk)
        rcases stk_ch v η x m with ⟨k, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
        · exact .inl ⟨k, by omega, h2, fun k' a b => h3 k' (lt k' a b) b, e.trans h4⟩
        · exact .inr ⟨fun k a b => h1 k (lt k a b) b, e.trans h2⟩
    · have e : stk v η (m+1) x = stk v η m x := by show (if h : m < n then _ else _) = _; rw [dif_neg h]
      rcases stk_ch v η x m with ⟨k, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact .inl ⟨k, by omega, h2, fun k' a b => h3 k' (by omega) b, e.trans h4⟩
      · exact .inr ⟨fun k a b => h1 k (by omega) b, e.trans h2⟩
end
section
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d]
local notation "𝐘" => Ysy b ε hor d
lemma mrun_ch (x : Sl d) : ∀ (M : List (ℝ × ItY b ε hor (d := d))) (η : Msk d b), Inc M →
    (∃ s v, (s, (.inr v : ItY b ε hor (d := d))) ∈ M ∧ x ∈ (𝐘).X v.1 ∧ (∀ s' v', (s', (.inr v' : ItY b ε hor (d := d))) ∈ M → x ∈ (𝐘).X v'.1 → s' ≤ s) ∧ mrun b ε hor M η x = mask (Y := 𝐘) (v.2.2 x)) ∨
    ((∀ s v, (s, (.inr v : ItY b ε hor (d := d))) ∈ M → x ∉ (𝐘).X v.1) ∧ mrun b ε hor M η x = η x)
  | [], η, _ => .inr ⟨fun s v h => absurd h List.not_mem_nil, rfl⟩
  | (r, .inl e) :: M, η, h => by
    have cl : ∀ s v, (s, (.inr v : ItY b ε hor (d := d))) ∈ (r, .inl e) :: M → (s, (.inr v : ItY b ε hor (d := d))) ∈ M := fun s v h => (List.mem_cons.1 h).elim (fun q => by simp at q) id
    rcases mrun_ch x M η (List.pairwise_cons.1 h).2 with ⟨s, v, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · exact .inl ⟨s, v, List.mem_cons_of_mem _ h1, h2, fun s' v' a b => h3 s' v' (cl _ _ a) b, h4⟩
    · exact .inr ⟨fun s v a => h1 s v (cl _ _ a), h2⟩
  | (r, .inr w) :: M, η, h => by
    have h' := List.pairwise_cons.1 h
    rcases mrun_ch x M (upd b ε hor w η) h'.2 with ⟨s, v, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · refine .inl ⟨s, v, List.mem_cons_of_mem _ h1, h2, fun s' v' a b => ?_, h4⟩
      rcases List.mem_cons.1 a with q | a
      · exact ((Prod.ext_iff.1 q).1).le.trans (h'.1 _ h1).le
      · exact h3 s' v' a b
    · by_cases hx : x ∈ (𝐘).X w.1
      · refine .inl ⟨r, w, List.mem_cons_self .., hx, fun s' v' a b => ?_, h2.trans (if_pos hx)⟩
        rcases List.mem_cons.1 a with q | a
        · exact ((Prod.ext_iff.1 q).1).le
        · exact absurd b (h1 s' v' a)
      · refine .inr ⟨fun s v a => ?_, h2.trans (if_neg hx)⟩
        rcases List.mem_cons.1 a with q | a
        · have := (Prod.ext_iff.1 q).2; simp only [Sum.inr.injEq] at this; rw [this]; exact hx
        · exact h1 s v a
lemma Vet_dec : ∀ (M : List (ℝ × ItY b ε hor (d := d))) (η : Msk d b), Vet b ε hor M η ↔ ∀ M1 r e M2, M = M1 ++ (r, .inl e) :: M2 → ∀ x : Pl d, tch (Sum.inl e : Ac d) x → mrun b ε hor M1 η x = none
  | [], η => ⟨fun _ M1 r e M2 h => by simp at h, fun _ => trivial⟩
  | (r, .inl e) :: M, η => by
    show (_ ∧ Vet b ε hor M η) ↔ _; rw [Vet_dec M η]
    constructor
    · rintro ⟨h1, h2⟩ M1 r' e' M2 h
      cases M1 with
      | nil => simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, Sum.inl.injEq] at h; obtain ⟨⟨-, rfl⟩, -⟩ := h; exact h1
      | cons p M1 => simp only [List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, h⟩ := h; exact h2 M1 r' e' M2 h
    · exact fun H => ⟨H [] r e M rfl, fun M1 r' e' M2 h => H ((r, .inl e) :: M1) r' e' M2 (by rw [h]; rfl)⟩
  | (s, .inr v) :: M, η => by
    show Vet b ε hor M (upd b ε hor v η) ↔ _; rw [Vet_dec M]
    constructor
    · intro H M1 r' e' M2 h
      cases M1 with
      | nil => simp at h
      | cons p M1 => simp only [List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, h⟩ := h; exact H M1 r' e' M2 h
    · exact fun H M1 r' e' M2 h => H ((s, .inr v) :: M1) r' e' M2 (by rw [h]; rfl)
lemma VM_dec : ∀ (M : List (ℝ × ItY b ε hor (d := d))) (η : Msk d b), (∀ M1 s v M2, M = M1 ++ (s, .inr v) :: M2 → ∀ x ∈ (𝐘).X v.1, mrun b ε hor M1 η x = mask (Y := 𝐘) (v.2.1 x)) → VM b ε hor M η
  | [], η, _ => trivial
  | (r, .inl e) :: M, η, H => VM_dec M η fun M1 s v M2 h => H ((r, .inl e) :: M1) s v M2 (by rw [h]; rfl)
  | (s, .inr v) :: M, η, H => ⟨H [] s v M rfl, VM_dec M _ fun M1 s' v' M2 h => H ((s, .inr v) :: M1) s' v' M2 (by rw [h]; rfl)⟩
/-- the vertices of `M` are those of `(v, u)` -/
def Vx (M : List (ℝ × ItY b ε hor (d := d))) {n : ℕ} (v : Fin n → (𝐘).V) (u : Fin n → ℝ) : Prop := ∀ s w, (s, (.inr w : ItY b ε hor (d := d))) ∈ M ↔ ∃ k, s = u k ∧ w = v k
/-- **failed labels along the list** -/
lemma mrun_stk {M : List (ℝ × ItY b ε hor (d := d))} (hM : Inc M) {n : ℕ} {v : Fin n → (𝐘).V} {u : Fin n → ℝ} (hu : StrictMono u) (η : Msk d b) (m : ℕ)
    (h : ∀ s w, (s, (.inr w : ItY b ε hor (d := d))) ∈ M ↔ ∃ k : Fin n, (k:ℕ) < m ∧ s = u k ∧ w = v k) : mrun b ε hor M η = stk (Y := 𝐘) v η m := by
  funext x
  rcases mrun_ch b ε hor x M η hM with ⟨s, w, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · obtain ⟨k, hk, rfl, rfl⟩ := (h s w).1 h1
    rcases stk_ch (Y := 𝐘) v η x m with ⟨k', a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · have e : k' = k := le_antisymm (hu.le_iff_le.1 (h3 _ _ ((h _ _).2 ⟨k', a1, rfl, rfl⟩) a2)) (a3 k hk h2)
      rw [h4, a4, e]
    · exact absurd h2 (a1 k hk)
  · rcases stk_ch (Y := 𝐘) v η x m with ⟨k', a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · exact absurd a2 (h1 _ _ ((h _ _).2 ⟨k', a1, rfl, rfl⟩))
    · rw [h2, a2]
/-- the part before an element -/
lemma pre_mem {M M1 M2 : List (ℝ × ItY b ε hor (d := d))} {p : ℝ × ItY b ε hor (d := d)} (hM : Inc M) (e : M = M1 ++ p :: M2) (q : ℝ × ItY b ε hor (d := d)) : q ∈ M1 ↔ q ∈ M ∧ q.1 < p.1 := by
  subst e
  have h := List.pairwise_append.1 hM
  have h2 := List.pairwise_cons.1 h.2.1
  constructor
  · exact fun hq => ⟨List.mem_append_left _ hq, h.2.2 q hq p (List.mem_cons_self ..)⟩
  · rintro ⟨hq, lt⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd lt (lt_irrefl _)
      · exact absurd (lt.trans (h2.1 q hq)) (lt_irrefl _)
lemma mrun_pre {M : List (ℝ × ItY b ε hor (d := d))} {n : ℕ} {v : Fin n → (𝐘).V} {u : Fin n → ℝ} (hM : Inc M) (hv : Vx b ε hor M v u) (hu : StrictMono u) (η : Msk d b) {M1 M2 : List (ℝ × ItY b ε hor (d := d))} {p : ℝ × ItY b ε hor (d := d)} (e : M = M1 ++ p :: M2) (m : ℕ)
    (hm : ∀ k : Fin n, (k:ℕ) < m ↔ u k < p.1) : mrun b ε hor M1 η = stk (Y := 𝐘) v η m := by
  refine mrun_stk b ε hor (by rw [e] at hM; exact (List.pairwise_append.1 hM).1) hu η m fun s w => ?_
  rw [pre_mem b ε hor hM e, hv]
  constructor
  · rintro ⟨⟨k, rfl, rfl⟩, h⟩; exact ⟨k, (hm k).2 h, rfl, rfl⟩
  · rintro ⟨k, h, rfl, rfl⟩; exact ⟨⟨k, rfl, rfl⟩, (hm k).1 h⟩
lemma VM_of {M : List (ℝ × ItY b ε hor (d := d))} {n : ℕ} {v : Fin n → (𝐘).V} {u : Fin n → ℝ} (hM : Inc M) (hv : Vx b ε hor M v u) (hu : StrictMono u) (η : Msk d b) (inp : ∀ k : Fin n, ∀ x ∈ (𝐘).X (v k).1, stk (Y := 𝐘) v η k x = mask (Y := 𝐘) ((v k).2.1 x)) : VM b ε hor M η :=
  VM_dec b ε hor M η fun M1 s w M2 e x hx => by
    obtain ⟨k, rfl, rfl⟩ := (hv s w).1 (by rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..))
    rw [mrun_pre b ε hor hM hv hu η e k fun j => Fin.lt_def.symm.trans hu.lt_iff_lt.symm]; exact inp k x hx
lemma mrun_all {M : List (ℝ × ItY b ε hor (d := d))} {n : ℕ} {v : Fin n → (𝐘).V} {u : Fin n → ℝ} (hM : Inc M) (hv : Vx b ε hor M v u) (hu : StrictMono u) (η : Msk d b) : mrun b ε hor M η = stk (Y := 𝐘) v η n :=
  mrun_stk b ε hor hM hu η n fun s w => by rw [hv]; exact exists_congr fun k => (and_iff_right k.2).symm
lemma Vet_iff {M : List (ℝ × ItY b ε hor (d := d))} {n : ℕ} {v : Fin n → (𝐘).V} {u : Fin n → ℝ} (hM : Inc M) (hv : Vx b ε hor M v u) (hu : StrictMono u) (η : Msk d b) (hf : ∀ r e, (r, (.inl e : ItY b ε hor (d := d))) ∈ M → ∀ k, u k ≠ r) :
    Vet b ε hor M η ↔ ∀ r e, (r, (.inl e : ItY b ε hor (d := d))) ∈ M → ∀ x : Pl d, tch (Sum.inl e : Ac d) x → stk (Y := 𝐘) v η (Nt u r) x = none := by
  rw [Vet_dec]
  have k0 : ∀ {M1 r e M2}, M = M1 ++ (r, (.inl e : ItY b ε hor (d := d))) :: M2 → mrun b ε hor M1 η = stk (Y := 𝐘) v η (Nt u r) := fun {M1 r e M2} h =>
    mrun_pre b ε hor hM hv hu η h _ fun k => (lt_Nt hu r k).trans (lt_iff_le_and_ne.trans (and_iff_left (hf r e (by rw [h]; exact List.mem_append_right _ (List.mem_cons_self ..)) k))).symm
  constructor
  · intro H r e h x hx
    obtain ⟨M1, M2, h⟩ := List.append_of_mem h
    rw [← k0 h]; exact H M1 r e M2 h x hx
  · intro H M1 r e M2 h x hx
    rw [k0 h]; exact H r e (by rw [h]; exact List.mem_append_right _ (List.mem_cons_self ..)) x hx

/-! ## the veto on a history -/
variable (J : ℕ)
/-- the marks of the history are the marks of the configuration; free events at other times -/
structure Mkd (θ : (𝐘).Ω) (ω : Hs d) : Prop where
  h1 : ∀ i, isMk (ω.1.2.2 i) = true → ∃ k x, x ∈ (𝐘).X (θ.1.2.1 k).1 ∧ ω.2 i = θ.2 k ∧ ω.1.2.2 i = mkA b ε hor (θ.1.2.1 k) x
  h2 : ∀ k x, x ∈ (𝐘).X (θ.1.2.1 k).1 → ∃ i, ω.2 i = θ.2 k ∧ ω.1.2.2 i = mkA b ε hor (θ.1.2.1 k) x
  h3 : ∀ i k, isMk (ω.1.2.2 i) = false → ω.2 i ≠ θ.2 k
  h4 : ∀ i j, i < j → ω.2 i ≤ ω.2 j
  h5 : ∀ i, 0 < ω.2 i ∧ ω.2 i < J
/-- the veto without the continuous time -/
def V0 (θ : (𝐘).Ω) (ω : Hs d) : Prop := (∀ i x, isMk (ω.1.2.2 i) = false → tch (ω.1.2.2 i) x → stt θ (ω.2 i) (x : Sl d) = none) ∧ ∀ x : Sl d, θ.1.2.2 x ≠ none → ω.1.2.1 x = .e
theorem veto_iff [NeZero J] {θ : (𝐘).Ω} (hθ : θ.2 ∈ Simp θ.1.1 J) {ω : Hs d} (h : Mkd b ε hor J θ ω) : veto b ε hor d J ω θ ↔ V0 b ε hor θ ω := by
  classical
  have vW : ∀ x t, vl ω x t = Wa ω.1.1 ω.2 ω.1.2.2 ω.1.2.1 (· ≤ t) x := fun x t => vl_Wa ω.1.1 ω.2 ω.1.2.2 ω.1.2.1 x t
  have st := fun (x : Sl d) (t : ℝ) => stk_ch (Y := 𝐘) θ.1.2.1 θ.1.2.2 x (Nt θ.2 t)
  simp only [lt_Nt hθ.2] at st
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨H1, fun x hx => ?_⟩
    -- a time before everything
    obtain ⟨t, t0, tJ, hi, hk⟩ : ∃ t : ℝ, 0 < t ∧ t < J ∧ (∀ i, t < ω.2 i) ∧ ∀ k, t < θ.2 k := by
      have J0 : (0:ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
      let A : Finset ℝ := insert (J:ℝ) (Finset.univ.image ω.2 ∪ Finset.univ.image θ.2)
      have ne : A.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
      have mp : 0 < A.min' ne := by
        rcases Finset.mem_insert.1 (A.min'_mem ne) with e | e
        · rw [e]; exact J0
        · rcases Finset.mem_union.1 e with e | e
          · obtain ⟨i, -, e⟩ := Finset.mem_image.1 e; rw [← e]; exact (h.h5 i).1
          · obtain ⟨i, -, e⟩ := Finset.mem_image.1 e; rw [← e]; exact (hθ.1 i).1
      have lt : ∀ a ∈ A, A.min' ne / 2 < a := fun a ha => lt_of_lt_of_le (half_lt_self mp) (A.min'_le a ha)
      exact ⟨A.min' ne / 2, half_pos mp, lt _ (Finset.mem_insert_self _ _), fun i => lt _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
        fun i => lt _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
    have e1 : stt θ t x = θ.1.2.2 x := by
      rcases st x t with ⟨k, a, -⟩ | ⟨-, a⟩
      · exact absurd a (not_le.2 (hk k))
      · exact a
    have := H2 x t t0 tJ (by rw [e1]; exact hx)
    rw [vW, Wa_none (Dq := (· ≤ t)) fun j a _ => absurd a (not_le.2 (hi j))] at this; exact this
  · rintro ⟨H1, H2⟩
    refine ⟨H1, fun x t t0 tJ hx => ?_⟩
    rw [vW]
    by_cases ne : (Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true).Nonempty
    · set i := (Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true).max' ne with hi
      have hm := (Finset.mem_filter.1 (Finset.max'_mem _ ne)).2; rw [← hi] at hm
      have hl : ∀ j, ω.2 j ≤ t → (tu (ω.1.2.2 j) x).isSome = true → j ≤ i := fun j a b => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b⟩)
      have mon : ∀ j, j ≤ i → ω.2 j ≤ ω.2 i := fun j q => (lt_or_eq_of_le q).elim (h.h4 j i) fun e => by rw [e]
      -- every vertex at `x` up to `t` is not later than `i`
      have bd : ∀ k, θ.2 k ≤ t → x ∈ (𝐘).X (θ.1.2.1 k).1 → θ.2 k ≤ ω.2 i := fun k a hxk => by
        obtain ⟨j, e1, e2⟩ := h.h2 k x hxk
        rw [← e1]; exact mon j (hl j (e1.le.trans a) (by rw [e2, tu_mkA, if_pos rfl]; rfl))
      rw [Wa_max (Dq := (· ≤ t)) i hm.1 hm.2 hl]
      cases mki : isMk (ω.1.2.2 i) with
      | false =>
        refine absurd ?_ hx
        have n1 := H1 i x mki hm.2
        rcases st x t with ⟨k, a1, a2, a3, a4⟩ | ⟨a1, a2⟩
        · rcases st x (ω.2 i) with ⟨k', c1, c2, c3, c4⟩ | ⟨c1, c2⟩
          · have e : k' = k := le_antisymm (a3 k' (c1.trans hm.1) c2) (c3 k (bd k a1 a2) a2)
            rw [show stt θ t x = _ from a4, ← e, ← c4]; exact n1
          · exact absurd a2 (c1 k (bd k a1 a2))
        · rcases st x (ω.2 i) with ⟨k', c1, c2, c3, c4⟩ | ⟨c1, c2⟩
          · exact absurd c2 (a1 k' (c1.trans hm.1))
          · rw [show stt θ t x = _ from a2, ← c2]; exact n1
      | true =>
        obtain ⟨k, z, hz, e1, e2⟩ := h.h1 i mki
        have zx : z = x := (tch_mkA b ε hor (θ.1.2.1 k) z x).1 (by rw [← e2]; exact hm.2)
        subst zx
        rw [e2, tu_mkA, if_pos rfl]
        show b.prox _ = _
        rcases st z t with ⟨k', a1, a2, a3, a4⟩ | ⟨a1, -⟩
        · have e : k' = k := le_antisymm (hθ.2.le_iff_le.1 ((bd k' a1 a2).trans e1.le)) (a3 k (e1.symm.le.trans hm.1) hz)
          subst e
          refine prox_f b fun s => hx ?_
          rw [show stt θ t z = _ from a4]; exact (msk_n b ε hor (d := d)).2 s
        · exact absurd hz (a1 k (e1.symm.le.trans hm.1))
    · rw [Wa_none (Dq := (· ≤ t)) fun j a c => ne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, c⟩⟩]
      refine H2 x ?_
      rcases st x t with ⟨k, a1, a2, -⟩ | ⟨-, a⟩
      · obtain ⟨j, e1, e2⟩ := h.h2 k x a2
        exact absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, e1.le.trans a1, by rw [e2, tu_mkA, if_pos rfl]; rfl⟩⟩ ne
      · rw [show stt θ t x = _ from a] at hx; exact hx
end
end FH.PD
#print axioms FH.PD.veto_iff
#print axioms FH.PD.Vet_iff
