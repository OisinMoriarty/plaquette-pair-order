/-
FH.R6_Con: **the supports `S_Z` of the primitives are connected, and `|S_Z| + diam S_Z ≤ 14|Z|`** (`szr_conn`, `szr_size`: clauses `conn` of Definition C.3 and `size` of Input C.0). No axioms, no `sorry`.
-/
import FH.R6_Bc
import FH.PC_Gam
open FH.C FH.PA FH.PB
set_option linter.all false
noncomputable section
namespace FH.R6
/-- a connected set of cells has at most as many unit steps in diameter as cells -/
theorem diam_card {M : PM} (d0 : ∀ x, M.dist x x = 0) (tri : ∀ x y z, M.dist x z ≤ M.dist x y + M.dist y z) (near : ∀ x y, M.touch x y → M.dist x y ≤ 1) {X : Finset M.Cell} (h : M.conn X) : M.diam X ≤ X.card := by
  classical
  have key : ∀ x ∈ X, ∀ y, Relation.ReflTransGen (fun u v => v ∈ X ∧ M.touch u v) x y → ∀ r ≤ ⌈M.dist x y⌉₊, ∃ z ∈ X, ⌈M.dist x z⌉₊ = r := fun x hx y hy => by
    induction hy with
    | refl => intro r hr; rw [d0, Nat.ceil_zero] at hr; exact ⟨x, hx, by rw [d0, Nat.ceil_zero]; omega⟩
    | @tail y y' _ s ih =>
      intro r hr
      by_cases c : r ≤ ⌈M.dist x y⌉₊
      · exact ih r c
      · have a : ⌈M.dist x y'⌉₊ ≤ ⌈M.dist x y⌉₊ + 1 := Nat.ceil_le.2 (by
          have := tri x y y'; have := near _ _ s.2; have := Nat.le_ceil (M.dist x y); push_cast; linarith)
        exact ⟨y', s.1, by omega⟩
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro a (rfl | ⟨x, hx, y, hy, rfl⟩)
  · positivity
  · have s : Finset.range (⌈M.dist x y⌉₊ + 1) ⊆ X.image fun z => ⌈M.dist x z⌉₊ := fun r hr => by
      obtain ⟨z, h1, h2⟩ := key x hx y (h.2 x hx y hy) r (by have := Finset.mem_range.1 hr; omega)
      exact Finset.mem_image.2 ⟨z, h1, h2⟩
    have c := (Finset.card_le_card s).trans Finset.card_image_le
    rw [Finset.card_range] at c
    refine (Nat.le_ceil _).trans ?_; exact_mod_cast (by omega : ⌈M.dist x y⌉₊ ≤ X.card)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma lc_none (c : Pl d × Fin J) : (c, (none : Option (Fin 3))) = Lcc d J ![(c.1.1 : ℕ), (c.1.2 : ℕ), (c.2 : ℕ)] none := by
  have z : ∀ (n : ℕ) [NeZero n] (u : Fin n), ((((u : ℕ) : ℤ) % n).toNat) = (u : ℕ) := fun n _ u => by rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast u.2)]; simp
  obtain ⟨⟨x, y⟩, t⟩ := c
  exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ Prod.mk (Fin.ext (z d x).symm) (Fin.ext (z d y).symm)) (Fin.ext (z J t).symm)) rfl
lemma lc_some (c : Pl d × Fin J) (k : Fin 3) : (c, some k) = Lcc d J ![(c.1.1 : ℕ), (c.1.2 : ℕ), (c.2 : ℕ)] (some k) := by
  have := congrArg Prod.fst (lc_none c); exact Prod.ext this rfl
lemma lc_nxt (c : Pl d × Fin J) (k : Fin 3) : (nxt (d := d) (J := J) c k, (none : Option (Fin 3))) = Lcc d J (Function.update ![(c.1.1 : ℕ), (c.1.2 : ℕ), (c.2 : ℕ)] k (![((c.1.1 : ℕ) : ℤ), (c.1.2 : ℕ), (c.2 : ℕ)] k + 1)) none := by
  have h := congrArg Prod.fst (lc_none c)
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  fin_cases k
  · exact Prod.ext (Prod.ext rfl h2) rfl
  · exact Prod.ext (Prod.ext rfl h2) rfl
  · exact Prod.ext (Prod.ext h1 rfl) rfl
lemma hfs (i j : Fin 3) : hf (some i) j = hf none j + if i = j then 1 / 2 else 0 := by
  unfold hf; rw [if_neg (by simp : ¬ (none : Option (Fin 3)) = some j)]; by_cases h : i = j <;> simp [h]
lemma tch1 (c : Pl d × Fin J) (k : Fin 3) : dP d J (pos ((c, none) : RC d J)) (pos ((c, some k) : RC d J)) ≤ 1 / 2 := by
  rw [lc_none, lc_some]; exact touch_L fun j => by rw [hfs]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
lemma tch2 (c : Pl d × Fin J) (k : Fin 3) : dP d J (pos ((c, some k) : RC d J)) (pos ((nxt (d := d) (J := J) c k, none) : RC d J)) ≤ 1 / 2 := by
  rw [lc_nxt, lc_some]; refine touch_L fun j => ?_
  rw [hfs]
  by_cases h : k = j
  · subst h; rw [if_pos rfl, Function.update_self]; push_cast; rw [abs_le]; constructor <;> linarith
  · rw [if_neg h, Function.update_of_ne (Ne.symm h), abs_le]; constructor <;> linarith
/-- **`S_Z` is connected** -/
theorem szr_conn (P : Params) (hor : Bool) {Z : Finset (Pl d × Fin J)} (ne : Z.Nonempty) (h : FH.A.Hist.CConn (AR.cadj (nbS d) J true) Z) : (pmC d J P hor).conn (SZr d J Z) := by
  classical
  have m0 : ∀ {c}, c ∈ Z → ((c, none) : RC d J) ∈ SZr d J Z := fun hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
  have m1 : ∀ {c k}, (c ∈ Z ∨ nxt (d := d) (J := J) c k ∈ Z) → ((c, some k) : RC d J) ∈ SZr d J Z := fun hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
  let rel : RC d J → RC d J → Prop := fun u v => u ∈ SZr d J Z ∧ v ∈ SZr d J Z ∧ dP d J (pos u) (pos v) ≤ 1 / 2
  have sy : Symmetric rel := fun u v h => ⟨h.2.1, h.1, by rw [dP_symm]; exact h.2.2⟩
  have st : ∀ {c k}, c ∈ Z → nxt (d := d) (J := J) c k ∈ Z → Relation.ReflTransGen rel (c, none) (nxt (d := d) (J := J) c k, none) := fun {c k} a b =>
    .head ⟨m0 a, m1 (k := k) (.inl a), tch1 c k⟩ (.single ⟨m1 (.inl a), m0 b, tch2 c k⟩)
  have w : ∀ x ∈ Z, ∀ y ∈ Z, Relation.ReflTransGen rel ((x, none) : RC d J) (y, none) := fun x hx y hy => by
    have := h.2 x hx y hy
    induction this with
    | refl => exact .refl
    | @tail y y' _ s ih =>
      refine (ih s.1).trans ?_
      obtain ⟨k, e | e⟩ := (cadj_iff (d := d) J y y').1 s.2.2
      · subst e; exact st s.1 s.2.1
      · have := st (c := y') (k := k) s.2.1 (by rw [e]; exact s.1)
        rw [e] at this; exact Relation.ReflTransGen.symmetric sy this
  have r : ∀ x ∈ SZr d J Z, ∃ c ∈ Z, Relation.ReflTransGen rel x (c, none) := fun x hx => by
    obtain ⟨c, o⟩ := x
    have hx' := (Finset.mem_filter.1 hx).2
    cases o with
    | none => exact ⟨c, hx', .refl⟩
    | some k =>
      rcases hx' with a | a
      · exact ⟨c, a, .single (sy ⟨m0 a, hx, tch1 c k⟩)⟩
      · exact ⟨_, a, .single ⟨hx, m0 a, tch2 c k⟩⟩
  obtain ⟨z, hz⟩ := ne
  refine ⟨⟨_, m0 hz⟩, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, h1⟩ := r x hx; obtain ⟨c, hc, h2⟩ := r y hy
  exact ((h1.trans (w a ha c hc)).trans (Relation.ReflTransGen.symmetric sy h2)).mono fun u v h => ⟨h.2.1, h.2.2⟩
lemma szr_card (Z : Finset (Pl d × Fin J)) : (SZr d J Z).card ≤ 7 * Z.card := by
  classical
  have s : SZr d J Z ⊆ Z.image (fun c => ((c, none) : RC d J)) ∪ ((Z ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p => ((p.1, some p.2) : RC d J)) ∪
      (Finset.univ : Finset (Fin 3)).biUnion fun k => (Finset.univ.filter fun c : Pl d × Fin J => nxt (d := d) (J := J) c k ∈ Z).image fun c => ((c, some k) : RC d J)) := fun x hx => by
    obtain ⟨c, o⟩ := x
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    cases o with
    | none => exact .inl ⟨c, hx', rfl⟩
    | some k =>
      rcases hx' with a | a
      · exact .inr (.inl ⟨(c, k), a, rfl⟩)
      · exact .inr (.inr ⟨k, c, a, rfl⟩)
  refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans ?_)
  have a1 : (Z.image fun c => ((c, none) : RC d J)).card ≤ Z.card := Finset.card_image_le
  have a2 : ((Z ×ˢ (Finset.univ : Finset (Fin 3))).image fun p => ((p.1, some p.2) : RC d J)).card ≤ Z.card * 3 := Finset.card_image_le.trans (by rw [Finset.card_product]; simp)
  have a3 : ((Finset.univ : Finset (Fin 3)).biUnion fun k => (Finset.univ.filter fun c : Pl d × Fin J => nxt (d := d) (J := J) c k ∈ Z).image fun c => ((c, some k) : RC d J)).card ≤ 3 * Z.card := by
    refine (Finset.card_biUnion_le_card_mul _ _ Z.card fun k _ => Finset.card_image_le.trans ?_).trans (by simp)
    exact Finset.card_le_card_of_injOn (fun c => nxt (d := d) (J := J) c k) (fun c hc => (Finset.mem_filter.1 hc).2) fun a _ b _ h => FH.PC.nxt_inj d J k h
  have := Finset.card_union_le ((Z ×ˢ (Finset.univ : Finset (Fin 3))).image fun p => ((p.1, some p.2) : RC d J)) ((Finset.univ : Finset (Fin 3)).biUnion fun k => (Finset.univ.filter fun c : Pl d × Fin J => nxt (d := d) (J := J) c k ∈ Z).image fun c => ((c, some k) : RC d J))
  omega
/-- **`|S_Z| + diam S_Z ≤ 14|Z|`** -/
theorem szr_size (P : Params) (hor : Bool) {Z : Finset (Pl d × Fin J)} (ne : Z.Nonempty) (h : FH.A.Hist.CConn (AR.cadj (nbS d) J true) Z) : ((SZr d J Z).card : ℝ) + (pmC d J P hor).diam (SZr d J Z) ≤ 14 * Z.card := by
  have g := bgeoC (d := d) (J := J) (P := P) (hor := hor)
  have a := diam_card g.dist0 g.tri g.near (szr_conn P hor ne h)
  have b : ((SZr d J Z).card : ℝ) ≤ 7 * Z.card := by exact_mod_cast szr_card Z
  linarith
end FH.R6
#print axioms FH.R6.szr_size
