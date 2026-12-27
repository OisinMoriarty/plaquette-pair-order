/-
FH.PE_Cfg: **(1) unique splitting of a valid configuration into components.** Configurations as lists (`cf`), tagged configurations `OQ` (every vertex with the number of its component), the components `al`, the merged configuration `be`.
For pairwise disjoint, nonadjacent footprints `Z i`: on the set `GG` of tagged configurations whose components have the footprints `Z i`, `be` is a bijection onto the valid configurations with footprint `⋃ Z i` and connected letter sets (`be_mem`, `be_inj`, `be_surj`), `al` is a bijection onto the families with distinct times (`al_inj`, `al_surj`).
No axioms, no `sorry`.
-/
import FH.PE_Lst
import FH.PC_A8
open MeasureTheory FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
def cf (ω : Y.Ω) : List (ℝ × Y.V) := List.ofFn fun k => (ω.2 k, ω.1.2.1 k)
lemma cf_ext {ω ω' : Y.Ω} (h : cf ω = cf ω') (e : ω.1.2.2 = ω'.1.2.2) : ω = ω' := by
  obtain ⟨⟨n, v, η⟩, u⟩ := ω; obtain ⟨⟨n', v', η'⟩, u'⟩ := ω'
  have h := List.ofFn_inj'.1 h
  obtain rfl : n = n' := congrArg Sigma.fst h
  have h := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  obtain rfl : v = v' := funext fun k => congrArg Prod.snd (congrFun h k)
  obtain rfl : u = u' := funext fun k => congrArg Prod.fst (congrFun h k)
  obtain rfl : η = η' := e
  rfl
lemma mem_cf {ω : Y.Ω} {a : ℝ × Y.V} : a ∈ cf ω ↔ ∃ k, a = (ω.2 k, ω.1.2.1 k) := by unfold cf; rw [List.mem_ofFn]; exact exists_congr fun k => eq_comm
lemma stk_R : ∀ {n : ℕ} (v : Fin n → Y.V) (u : Fin n → ℝ) (η : St Y), StrictMono u →
    (∀ t, stk v η (Nt u t) = stR (List.ofFn fun k => (u k, v k)) η t) ∧ stk v η n = srn (List.ofFn fun k => (u k, v k)) η ∧
    ((∀ k : Fin n, ∀ x ∈ Y.X (v k).1, stk v η k x = mask ((v k).2.1 x)) ↔ VL (List.ofFn fun k => (u k, v k)) η)
  | 0, v, u, η, _ => ⟨fun t => by have : Nt u t = 0 := by { unfold Nt; simp }
                                  rw [this]; rfl, rfl, ⟨fun _ => trivial, fun _ k => k.elim0⟩⟩
  | n+1, v, u, η, h => by
    have h' : StrictMono (Fin.tail u) := fun i j k => h (Fin.succ_lt_succ_iff.2 k)
    obtain ⟨r1, r2, r3⟩ := stk_R (Fin.tail v) (Fin.tail u) (FH.PC.A8.upd (v 0) η) h'
    rw [List.ofFn_succ]
    refine ⟨fun t => ?_, (FH.PC.A8.stk_tail v η n).trans r2, ?_⟩
    · show _ = if u 0 ≤ t then _ else _
      split_ifs with c
      · rw [FH.PC.A8.Nt_ge c, FH.PC.A8.stk_tail]; exact r1 t
      · rw [FH.PC.A8.Nt_lt h (not_le.1 c)]; rfl
    · show _ ↔ (∀ x ∈ Y.X (v 0).1, η x = mask ((v 0).2.1 x)) ∧ _
      refine Fin.forall_fin_succ.trans (and_congr Iff.rfl (Iff.trans ?_ r3))
      exact forall_congr' fun k => forall_congr' fun x => forall_congr' fun hx => by
        rw [show ((k.succ : Fin (n+1)) : ℕ) = (k:ℕ) + 1 from rfl, FH.PC.A8.stk_tail]; rfl
/-- `Valid` for lists -/
structure VaL (L : List (ℝ × Y.V)) (η : St Y) : Prop where
  off : ∀ a ∈ L, ∀ x, x ∉ Y.X a.2.1 → a.2.2.1 x = Y.e ∧ a.2.2.2 x = Y.e
  inp : VL L η
  fail : ∀ x l, η x = some l → Y.succ l = false
  seam : srn L η = η
lemma stt_R {ω : Y.Ω} (h : StrictMono ω.2) (t : ℝ) : stt ω t = stR (cf ω) ω.1.2.2 t := (stk_R _ _ _ h).1 t
lemma val_iff {ω : Y.Ω} (h : StrictMono ω.2) : Valid true ω ↔ VaL (cf ω) ω.1.2.2 := by
  have r := stk_R ω.1.2.1 ω.2 ω.1.2.2 h
  constructor
  · intro v
    refine ⟨fun a ha => ?_, r.2.2.1 v.inp, v.fail, r.2.1.symm.trans v.seam⟩
    obtain ⟨k, rfl⟩ := mem_cf.1 ha; exact v.off k
  · exact fun v => ⟨fun k => v.off _ (mem_cf.2 ⟨k, rfl⟩), r.2.2.2 v.inp, v.fail, r.2.1.trans v.seam⟩
/-- the footprint without volumes -/
def FtL (J : ℕ) (L : List (ℝ × Y.V)) (η : St Y) (x : S) (k : ℕ) : Prop := (∃ a ∈ L, x ∈ Y.X a.2.1 ∧ ⌊a.1⌋₊ = k) ∨ ∃ t : ℝ, 0 ≤ t ∧ t < J ∧ ⌊t⌋₊ = k ∧ stR L η t x ≠ none
lemma slab1 {t : ℝ} {j : ℕ} : t ∈ slabS 1 j ↔ 0 ≤ t ∧ ⌊t⌋₊ = j := by
  unfold slabS; rw [mul_one, mul_one, Set.mem_Ico]
  constructor
  · intro h; have h0 := (Nat.cast_nonneg (α := ℝ) j).trans h.1; exact ⟨h0, (Nat.floor_eq_iff h0).2 h⟩
  · rintro ⟨h0, h⟩; exact (Nat.floor_eq_iff h0).1 h
lemma foot_iff {J : ℕ} {ω : Y.Ω} (h : ω.2 ∈ Simp ω.1.1 J) (x : S) (j : Fin J) : (x, j) ∈ foot 1 J ω ↔ FtL J (cf ω) ω.1.2.2 x j := by
  classical
  unfold foot FtL; rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨_, mem_cf.2 ⟨k, rfl⟩, h1, (slab1.1 h2).2⟩
    · rintro ⟨a, ha, h1, h2⟩; obtain ⟨k, rfl⟩ := mem_cf.1 ha; exact ⟨k, h1, slab1.2 ⟨(h.1 k).1.le, h2⟩⟩
  · constructor
    · intro p
      obtain ⟨t, h1, h2⟩ := nonempty_of_measure_ne_zero p.ne'
      have q := slab1.1 h1
      refine ⟨t, q.1, ?_, q.2, by rw [← stt_R h.2]; exact h2⟩
      exact (Nat.lt_of_floor_lt (by rw [q.2]; exact j.2))
    · rintro ⟨t, t0, tJ, h1, h2⟩
      have hs := slab1.2 ⟨t0, h1⟩
      -- constant on a right neighbourhood
      let A : Finset ℝ := insert (((j:ℕ):ℝ) + 1) ((Finset.univ.image ω.2).filter fun s => t < s)
      have ne : A.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
      have tm : t < A.min' ne := by
        rcases Finset.mem_insert.1 (A.min'_mem ne) with e | e
        · rw [e]; have := hs.2; rwa [mul_one] at this
        · exact (Finset.mem_filter.1 e).2
      have sub : Set.Ico t (A.min' ne) ⊆ Fset 1 ω x j := fun r hr => by
        refine ⟨⟨hs.1.trans hr.1, ?_⟩, ?_⟩
        · rw [mul_one]; exact hr.2.trans_le (A.min'_le _ (Finset.mem_insert_self _ _))
        · have : Nt ω.2 r = Nt ω.2 t := by
            unfold Nt; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun q => ?_, fun q => q.trans hr.1⟩
            by_contra c
            exact absurd (hr.2.trans_le (A.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), not_le.1 c⟩)))) (not_lt.2 q)
          unfold stt; rw [this]; rw [← stt_R h.2] at h2; exact h2
      refine lt_of_lt_of_le ?_ (measure_mono sub)
      rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.2 (sub_pos.2 tm)

/-! ## tagged configurations -/
variable (Y) in
abbrev QQ (N : ℕ) := Σ n : ℕ, (Fin n → Y.V × Fin N) × (Fin N → St Y)
variable (Y) in
abbrev OQ (N : ℕ) := Σ q : QQ Y N, (Fin q.1 → ℝ)
instance (N : ℕ) : Countable (QQ Y N) := inferInstance
variable {N : ℕ}
def Tq (ω : OQ Y N) : TL Y (Fin N) := List.ofFn fun k => ((ω.2 k, (ω.1.2.1 k).1), (ω.1.2.1 k).2)
open Classical in
def mη (ηs : Fin N → St Y) : St Y := fun x => if h : ∃ i, ηs i x ≠ none then ηs h.choose x else none
def be (ω : OQ Y N) : Y.Ω := ⟨⟨ω.1.1, fun k => (ω.1.2.1 k).1, mη ω.1.2.2⟩, ω.2⟩
/-- the vertices of component `i` -/
def lq (q : QQ Y N) (i : Fin N) : List (Fin q.1) := (List.finRange q.1).filter fun k => decide ((q.2.1 k).2 = i)
def al (ω : OQ Y N) : Fin N → Y.Ω := fun i => ⟨⟨(lq ω.1 i).length, fun j => (ω.1.2.1 ((lq ω.1 i).get j)).1, ω.1.2.2 i⟩, fun j => ω.2 ((lq ω.1 i).get j)⟩
lemma cf_be (ω : OQ Y N) : cf (be ω) = un (Tq ω) := by unfold un Tq; rw [List.map_ofFn]; rfl
lemma cf_al (ω : OQ Y N) (i : Fin N) : cf (al ω i) = fi i (Tq ω) := by
  have e : Tq ω = (List.finRange ω.1.1).map fun k => ((ω.2 k, (ω.1.2.1 k).1), (ω.1.2.1 k).2) := by unfold Tq; rw [List.ofFn_eq_map]
  unfold fi; rw [e, List.filter_map, List.map_map]
  have e2 : (List.finRange ω.1.1).filter ((fun a : (ℝ × Y.V) × Fin N => decide (a.2 = i)) ∘ fun k => ((ω.2 k, (ω.1.2.1 k).1), (ω.1.2.1 k).2)) = lq ω.1 i := rfl
  rw [e2]
  conv_rhs => rw [← List.ofFn_get (lq ω.1 i), List.map_ofFn]
  rfl
lemma Tq_ext {ω ω' : OQ Y N} (h : Tq ω = Tq ω') (e : ω.1.2.2 = ω'.1.2.2) : ω = ω' := by
  obtain ⟨⟨n, v, η⟩, u⟩ := ω; obtain ⟨⟨n', v', η'⟩, u'⟩ := ω'
  have h := List.ofFn_inj'.1 h
  obtain rfl : n = n' := congrArg Sigma.fst h
  have h := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  obtain rfl : v = v' := funext fun k => Prod.ext (congrArg (fun p : (ℝ × Y.V) × Fin N => p.1.2) (congrFun h k)) (congrArg (fun p : (ℝ × Y.V) × Fin N => p.2) (congrFun h k))
  obtain rfl : u = u' := funext fun k => congrArg (fun p : (ℝ × Y.V) × Fin N => p.1.1) (congrFun h k)
  obtain rfl : η = η' := e
  rfl
/-- tagged configuration of a list -/
def ofT (T : TL Y (Fin N)) (ηs : Fin N → St Y) : OQ Y N := ⟨⟨T.length, fun k => ((T.get k).1.2, (T.get k).2), ηs⟩, fun k => (T.get k).1.1⟩
lemma Tq_of (T : TL Y (Fin N)) (ηs : Fin N → St Y) : Tq (ofT T ηs) = T := List.ofFn_get T

/-! ## the sets -/
variable (nbr : S → S → Prop) {J : ℕ}
/-- connected (and nonempty) set of sites -/
def CnX (X : Finset S) : Prop := X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ nbr a b) x y
/-- valid configurations with footprint `Z` and connected letter sets -/
def SS (Z : Finset (S × Fin J)) : Set Y.Ω := {ω | ω.2 ∈ Simp ω.1.1 J ∧ (Valid true ω ∧ foot 1 J ω = Z) ∧ ∀ k, CnX nbr (Y.X (ω.1.2.1 k).1)}
def GG (Z : Fin N → Finset (S × Fin J)) : Set (OQ Y N) := {ω | ω.2 ∈ Simp ω.1.1 J ∧ ∀ i, al ω i ∈ SS nbr (Z i)}
def Zq (Z : Fin N → Finset (S × Fin J)) (i : Fin N) (x : S) (k : ℕ) : Prop := ∃ h : k < J, (x, (⟨k, h⟩ : Fin J)) ∈ Z i
/-- pairwise disjoint and nonadjacent -/
def Apt (Z : Fin N → Finset (S × Fin J)) : Prop := ∀ i j, i ≠ j → ∀ c ∈ Z i, ∀ c' ∈ Z j, c ≠ c' ∧ ¬ cadj nbr J true c c'
variable {nbr} {Z : Fin N → Finset (S × Fin J)}
lemma Apt.t (h : Apt nbr Z) : ApT (Zq Z) where
  dj := fun i j x k n ⟨h1, a⟩ ⟨h2, b⟩ => (h i j n _ a _ b).1 rfl
  up := fun i j x k n ⟨h1, a⟩ ⟨h2, b⟩ => (h i j n _ a _ b).2 (.inr ⟨rfl, .inl rfl⟩)
lemma Apt.sm (h : Apt nbr Z) {i j : Fin N} {x : S} (a : Zq Z i x 0) (b : Zq Z j x (J-1)) : i = j := by
  by_contra n; obtain ⟨h1, a⟩ := a; obtain ⟨h2, b⟩ := b
  exact (h i j n _ a _ b).2 (.inr ⟨rfl, .inr (.inr ⟨rfl, .inl ⟨rfl, by show J - 1 + 1 = J; omega⟩⟩)⟩)
/-- a connected set in one slab lies in one component -/
lemma Apt.one (h : Apt nbr Z) {X : Finset S} (hX : CnX nbr X) {k : ℕ} (hU : ∀ x ∈ X, UZ (Zq Z) x k) : ∃ i, ∀ x ∈ X, Zq Z i x k := by
  obtain ⟨x0, h0⟩ := hX.1
  obtain ⟨i, hi⟩ := hU x0 h0
  refine ⟨i, fun x hx => ?_⟩
  induction hX.2 x0 h0 x hx with
  | refl => exact hi
  | tail _ s ih =>
    obtain ⟨h1, a⟩ := ih s.1
    obtain ⟨j, h2, b⟩ := hU _ s.2.1
    have : i = j := by by_contra n; exact (h i j n _ a _ b).2 (.inl ⟨rfl, s.2.2⟩)
    rw [this]; exact ⟨h2, b⟩
lemma mη_cut (h : ApT (Zq Z)) {ηs : Fin N → St Y} (o : ∀ i x, ηs i x ≠ none → Zq Z i x 0) : (∀ i, ηs i = cut (Zq Z) i 0 (mη ηs)) ∧ ∀ x, mη ηs x ≠ none → UZ (Zq Z) x 0 := by
  classical
  have u : ∀ i x, ηs i x ≠ none → mη ηs x = ηs i x := fun i x hx => by
    have e : ∃ i, ηs i x ≠ none := ⟨i, hx⟩
    unfold mη; rw [dif_pos e]
    have : e.choose = i := by by_contra n; exact h.dj _ _ x 0 n (o _ x e.choose_spec) (o i x hx)
    rw [this]
  have w : ∀ x, mη ηs x ≠ none → ∃ i, ηs i x ≠ none := fun x hx => by
    by_contra c; exact hx (by unfold mη; exact dif_neg c)
  refine ⟨fun i => funext fun x => ?_, fun x hx => (w x hx).imp fun i hi => o i x hi⟩
  unfold cut; by_cases hx : ηs i x = none
  · split_ifs with z
    · by_contra c; obtain ⟨j, hj⟩ := w x fun q => c (hx.trans q.symm)
      have : i = j := by by_contra n; exact h.dj i j x 0 n z (o j x hj)
      subst this; exact hj hx
    · exact hx
  · rw [if_pos (o i x hx), u i x hx]
/-- a time after all vertices in the last slab -/
lemma last_t (hJ : 0 < J) (L : List (ℝ × Y.V)) (h : ∀ a ∈ L, a.1 < J) : ∃ t : ℝ, 0 ≤ t ∧ t < J ∧ ⌊t⌋₊ = J - 1 ∧ ∀ a ∈ L, a.1 ≤ t := by
  have base : ((J - 1 : ℕ) : ℝ) < J := Nat.cast_lt.2 (by omega)
  have : ∃ t : ℝ, ((J - 1 : ℕ) : ℝ) ≤ t ∧ t < J ∧ ∀ a ∈ L, a.1 ≤ t := by
    induction L with
    | nil => exact ⟨_, le_rfl, base, fun a h => absurd h List.not_mem_nil⟩
    | cons a L ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      refine ⟨max t a.1, h1.trans (le_max_left _ _), max_lt h2 (h a (List.mem_cons_self ..)), fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_max_right _ _
      · exact (h3 b hb).trans (le_max_left _ _)
  obtain ⟨t, h1, h2, h3⟩ := this
  have t0 := (Nat.cast_nonneg (α := ℝ) (J-1)).trans h1
  exact ⟨t, t0, h2, (Nat.floor_eq_iff t0).2 ⟨h1, by rwa [← Nat.cast_add_one, Nat.sub_add_cancel hJ]⟩, h3⟩
lemma Tq_Af {ω : OQ Y N} (h : ω.2 ∈ Simp ω.1.1 J) : Af 0 (Tq ω) ∧ ∀ a ∈ Tq ω, a.1.1 < J := by
  refine ⟨⟨fun a ha => ?_, List.pairwise_ofFn.2 fun i j k => h.2 k⟩, fun a ha => ?_⟩
  all_goals obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
  exacts [(h.1 k).1, (h.1 k).2]
lemma cn_L {ω : Y.Ω} {p : Finset S → Prop} : (∀ k, p (Y.X (ω.1.2.1 k).1)) ↔ ∀ a ∈ cf ω, p (Y.X a.2.1) :=
  ⟨fun h a ha => by obtain ⟨k, rfl⟩ := mem_cf.1 ha; exact h k, fun h k => h _ (mem_cf.2 ⟨k, rfl⟩)⟩
lemma foot_Zq {N : ℕ} {Z : Fin N → Finset (S × Fin J)} {i : Fin N} {ω : Y.Ω} (h : ω.2 ∈ Simp ω.1.1 J) (f : foot 1 J ω = Z i) (x : S) (k : ℕ) : Zq Z i x k ↔ k < J ∧ FtL J (cf ω) ω.1.2.2 x k := by
  constructor
  · rintro ⟨hk, a⟩; rw [← f] at a; exact ⟨hk, (foot_iff h x _).1 a⟩
  · rintro ⟨hk, a⟩; exact ⟨hk, by rw [← f]; exact (foot_iff h x ⟨k, hk⟩).2 a⟩
/-- what holds along a tagged configuration in `GG` -/
structure Run (Z : Fin N → Finset (S × Fin J)) (ω : OQ Y N) : Prop where
  st : ∀ i (t : ℝ), 0 ≤ t → t < J → stt (al ω i) t = cut (Zq Z) i ⌊t⌋₊ (stt (be ω) t)
  ow : ∀ t : ℝ, 0 ≤ t → t < J → ∀ x, stt (be ω) t x ≠ none → UZ (Zq Z) x ⌊t⌋₊
  gd : Gd (Tq ω) (mη ω.1.2.2) ω.1.2.2
  per : ∀ i, srn (fi i (Tq ω)) (ω.1.2.2 i) = ω.1.2.2 i
  cell : ∀ a ∈ Tq ω, ∀ x ∈ Y.X a.1.2.1, Zq Z a.2 x ⌊a.1.1⌋₊
/-- **merging: the whole is valid with footprint `⋃ Z i`** -/
theorem be_mem (hJ : 0 < J) (hZ : Apt nbr Z) {ω : OQ Y N} (h : ω ∈ GG nbr Z) : be ω ∈ SS nbr (Finset.univ.biUnion Z) ∧ Run Z ω := by
  classical
  obtain ⟨hs, hc⟩ := h
  have ap := hZ.t
  have J0 : (0:ℝ) < J := Nat.cast_pos.2 hJ
  obtain ⟨af, lJ⟩ := Tq_Af hs
  have fz := fun i => foot_Zq (Z := Z) (hc i).1 (hc i).2.1.2
  have vL := fun i => (val_iff (hc i).1.2).1 (hc i).2.1.1
  simp only [cf_al] at fz vL
  have cell : ∀ a ∈ Tq ω, ∀ x ∈ Y.X a.1.2.1, Zq Z a.2 x ⌊a.1.1⌋₊ := fun a ha x hx =>
    (fz a.2 x _).2 ⟨(Nat.floor_lt (af.1 a ha).le).2 (lJ a ha), .inl ⟨a.1, mem_fi.2 ha, hx, rfl⟩⟩
  have o0 : ∀ i x, ω.1.2.2 i x ≠ none → Zq Z i x 0 := fun i x hx => by
    refine (fz i x 0).2 ⟨hJ, .inr ⟨0, le_rfl, J0, Nat.floor_zero, ?_⟩⟩
    rw [stR_lt fun b hb => af.1 _ (mem_fi.1 hb)]; exact hx
  obtain ⟨m1, m2⟩ := mη_cut ap o0
  have f0 : ⌊(0:ℝ)⌋₊ = 0 := Nat.floor_zero
  have m1' : ∀ i, cut (Zq Z) i ⌊(0:ℝ)⌋₊ (mη ω.1.2.2) = ω.1.2.2 i := fun i => by rw [f0]; exact (m1 i).symm
  obtain ⟨r1, r2⟩ := mrg_run ap J (Tq ω) 0 (mη ω.1.2.2) le_rfl af lJ (fun i t p q x hx => by
    rw [m1' i] at hx; exact (fz i x _).2 ⟨(Nat.floor_lt p).2 q, .inr ⟨t, p, q, rfl, hx⟩⟩) cell J0 (by rw [f0]; exact m2)
  obtain ⟨c1, c2, c3⟩ := cut_run ap J (Tq ω) 0 (mη ω.1.2.2) le_rfl af lJ r1 cell J0
  simp only [m1'] at c1 c2 c3 r2
  have V := r2 fun i => (vL i).inp
  obtain ⟨t, t0, tJ, tf, ta⟩ := last_t hJ (un (Tq ω)) fun a ha => by obtain ⟨i, hi⟩ := mem_un.1 ha; exact lJ _ hi
  have se : srn (un (Tq ω)) (mη ω.1.2.2) = mη ω.1.2.2 := by
    have e1 : ∀ i, ω.1.2.2 i = cut (Zq Z) i (J-1) (srn (un (Tq ω)) (mη ω.1.2.2)) := fun i => by
      rw [← stR_ge ta, ← tf, ← c1 i t t0 tJ, stR_ge fun a ha => ta a (mem_un.2 ⟨i, mem_fi.1 ha⟩)]; exact (vL i).seam.symm
    funext x
    by_cases hx : srn (un (Tq ω)) (mη ω.1.2.2) x = none
    · rw [hx]; by_contra c
      obtain ⟨i, z⟩ := m2 x (Ne.symm c)
      have a := congrFun (m1 i) x; rw [show cut (Zq Z) i 0 (mη ω.1.2.2) x = _ from if_pos z, e1 i] at a
      apply c; rw [← a]; unfold cut; rw [hx, ite_self]
    · have o := r1 t t0 tJ x (by rw [stR_ge ta]; exact hx)
      obtain ⟨i, z⟩ := o; rw [tf] at z
      have a := congrFun (e1 i) x; rw [show cut (Zq Z) i (J-1) _ x = _ from if_pos z, m1 i] at a
      rw [← a]; unfold cut; split_ifs with z0
      · rfl
      · rw [show cut (Zq Z) i 0 (mη ω.1.2.2) x = none from if_neg z0] at a; exact absurd a.symm hx
  have hs' : (be ω).2 ∈ Simp (be ω).1.1 J := hs
  have vb : VaL (cf (be ω)) (be ω).1.2.2 := by
    rw [cf_be]
    exact ⟨fun a ha => by obtain ⟨i, hi⟩ := mem_un.1 ha; exact (vL i).off a (mem_fi.2 hi), V, fun x l hl => by
      obtain ⟨i, z⟩ := m2 x (by rw [show mη ω.1.2.2 x = some l from hl]; simp)
      exact (vL i).fail x l (by show ω.1.2.2 i x = _; rw [m1 i]; exact (if_pos z).trans hl), se⟩
  refine ⟨⟨hs', ⟨(val_iff hs'.2).2 vb, ?_⟩, ?_⟩, fun i t p q => ?_, fun t p q x hx => ?_, c3, fun i => (vL i).seam, cell⟩
  · ext ⟨x, k⟩
    rw [foot_iff hs', Finset.mem_biUnion, cf_be]
    constructor
    · rintro (⟨a, ha, hx, e⟩ | ⟨t, p, q, e, hx⟩)
      · obtain ⟨i, hi⟩ := mem_un.1 ha; obtain ⟨_, z⟩ := cell _ hi x hx
        refine ⟨i, Finset.mem_univ i, ?_⟩; simp only [e] at z; exact z
      · obtain ⟨i, _, z⟩ := r1 t p q x hx
        refine ⟨i, Finset.mem_univ i, ?_⟩; simp only [e] at z; exact z
    · rintro ⟨i, -, z⟩
      rcases ((fz i x k).1 ⟨k.2, z⟩).2 with ⟨a, ha, hx, e⟩ | ⟨t, p, q, e, hx⟩
      · exact .inl ⟨a, mem_un.2 ⟨i, mem_fi.1 ha⟩, hx, e⟩
      · refine .inr ⟨t, p, q, e, fun c => hx ?_⟩
        show stR (fi i (Tq ω)) (ω.1.2.2 i) t x = none
        rw [c1 i t p q]; unfold cut; rw [show stR (un (Tq ω)) (mη ω.1.2.2) t x = none from c, ite_self]
  · refine cn_L.2 fun a ha => ?_
    rw [cf_be] at ha; obtain ⟨i, hi⟩ := mem_un.1 ha
    exact (cn_L (p := CnX nbr)).1 (hc i).2.2 a (by rw [cf_al]; exact mem_fi.2 hi)
  · rw [stt_R (hc i).1.2, stt_R hs'.2, cf_al, cf_be]; exact c1 i t p q
  · rw [stt_R hs'.2, cf_be] at hx; exact r1 t p q x hx
/-- **splitting: existence** -/
theorem be_surj (hJ : 0 < J) (hZ : Apt nbr Z) {ω : Y.Ω} (h : ω ∈ SS nbr (Finset.univ.biUnion Z)) : ∃ ω' ∈ GG nbr Z, be ω' = ω := by
  classical
  obtain ⟨hs, ⟨hv, hf⟩, hc⟩ := h
  have ap := hZ.t
  have J0 : (0:ℝ) < J := Nat.cast_pos.2 hJ
  have vL := (val_iff hs.2).1 hv
  have uz : ∀ x k, FtL J (cf ω) ω.1.2.2 x k → k < J → UZ (Zq Z) x k := fun x k f hk => by
    have := (foot_iff hs x ⟨k, hk⟩).2 f; rw [hf, Finset.mem_biUnion] at this
    obtain ⟨i, -, hi⟩ := this; exact ⟨i, hk, hi⟩
  have fl : ∀ k, ⌊ω.2 k⌋₊ < J := fun k => (Nat.floor_lt (hs.1 k).1.le).2 (hs.1 k).2
  have tg : ∀ k, ∃ i, ∀ x ∈ Y.X (ω.1.2.1 k).1, Zq Z i x ⌊ω.2 k⌋₊ := fun k => hZ.one (hc k) fun x hx => uz x _ (.inl ⟨_, mem_cf.2 ⟨k, rfl⟩, hx, rfl⟩) (fl k)
  choose c hcz using tg
  let ω' : OQ Y N := ⟨⟨ω.1.1, fun k => (ω.1.2.1 k, c k), fun i => cut (Zq Z) i 0 ω.1.2.2⟩, ω.2⟩
  have hs' : ω'.2 ∈ Simp ω'.1.1 J := hs
  obtain ⟨af, lJ⟩ := Tq_Af hs'
  have un' : un (Tq ω') = cf ω := by unfold un Tq; rw [List.map_ofFn]; rfl
  have cell : ∀ a ∈ Tq ω', ∀ x ∈ Y.X a.1.2.1, Zq Z a.2 x ⌊a.1.1⌋₊ := fun a ha => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha; exact hcz k
  have ow : ∀ t, (0:ℝ) ≤ t → t < J → ∀ x, stR (un (Tq ω')) ω.1.2.2 t x ≠ none → UZ (Zq Z) x ⌊t⌋₊ := fun t p q x hx => uz x _ (.inr ⟨t, p, q, rfl, by rw [← un']; exact hx⟩) ((Nat.floor_lt p).2 q)
  have f0 : ⌊(0:ℝ)⌋₊ = 0 := Nat.floor_zero
  obtain ⟨c1, c2, c3⟩ := cut_run ap J (Tq ω') 0 ω.1.2.2 le_rfl af lJ ow cell J0
  rw [f0] at c1 c2 c3
  have o0 : ∀ x, ω.1.2.2 x ≠ none → UZ (Zq Z) x 0 := fun x hx => by
    have := ow 0 le_rfl J0 x (by rw [stR_lt fun b hb => by obtain ⟨i, hi⟩ := mem_un.1 hb; exact af.1 _ hi]; exact hx); rwa [f0] at this
  obtain ⟨t, t0, tJ, tf, ta⟩ := last_t hJ (un (Tq ω')) fun a ha => by obtain ⟨i, hi⟩ := mem_un.1 ha; exact lJ _ hi
  have seam : srn (un (Tq ω')) ω.1.2.2 = ω.1.2.2 := by rw [un']; exact vL.seam
  have oJ : ∀ x, ω.1.2.2 x ≠ none → UZ (Zq Z) x (J-1) := fun x hx => by
    have := ow t t0 tJ x (by rw [stR_ge ta, seam]; exact hx); rwa [tf] at this
  refine ⟨ω', ⟨hs', fun i => ?_⟩, cf_ext (by rw [cf_be, un']) ?_⟩
  · have si : (al ω' i).2 ∈ Simp (al ω' i).1.1 J := by
      refine ⟨fun j => hs.1 _, fun j k l => ?_⟩
      have p : ((Tq ω').filter fun a => decide (a.2 = i)).Pairwise fun a b => a.1.1 < b.1.1 := af.2.sublist List.filter_sublist
      have p2 : (cf (al ω' i)).Pairwise fun a b => a.1 < b.1 := by rw [cf_al]; unfold fi; rw [List.pairwise_map]; exact p
      exact List.pairwise_ofFn.1 p2 l
    have vi : VaL (cf (al ω' i)) (al ω' i).1.2.2 := by
      rw [cf_al]
      refine ⟨fun a ha => vL.off a (by rw [← un']; exact mem_un.2 ⟨i, mem_fi.1 ha⟩), c2 (by rw [un']; exact vL.inp) i, fun x l hl => vL.fail x l ?_, ?_⟩
      · have hl : cut (Zq Z) i 0 ω.1.2.2 x = some l := hl
        unfold cut at hl; split_ifs at hl; exact hl
      · show srn (fi i (Tq ω')) (cut (Zq Z) i 0 ω.1.2.2) = cut (Zq Z) i 0 ω.1.2.2
        rw [← stR_ge fun a ha => ta a (mem_un.2 ⟨i, mem_fi.1 ha⟩), c1 i t t0 tJ, stR_ge ta, seam, tf]
        funext x; unfold cut; by_cases hx : ω.1.2.2 x = none
        · rw [hx, ite_self, ite_self]
        · refine if_congr ⟨fun z => ?_, fun z => ?_⟩ rfl rfl
          · obtain ⟨j, zj⟩ := o0 x hx; rw [← hZ.sm zj z]; exact zj
          · obtain ⟨j, zj⟩ := oJ x hx; rw [hZ.sm z zj]; exact zj
    refine ⟨si, ⟨(val_iff si.2).2 vi, ?_⟩, ?_⟩
    · ext ⟨x, k⟩
      rw [foot_iff si, cf_al]
      constructor
      · rintro (⟨a, ha, hx, e⟩ | ⟨r, p, q, e, hx⟩)
        · obtain ⟨_, z⟩ := cell _ (mem_fi.1 ha) x hx; simp only [e] at z; exact z
        · have hx : stR (fi i (Tq ω')) (cut (Zq Z) i 0 ω.1.2.2) r x ≠ none := hx
          rw [c1 i r p q] at hx
          have z : Zq Z i x ⌊r⌋₊ := by by_contra z; exact hx (if_neg z)
          obtain ⟨_, z⟩ := z; simp only [e] at z; exact z
      · intro z
        have fw : FtL J (cf ω) ω.1.2.2 x k := (foot_iff hs x k).1 (by rw [hf]; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, z⟩)
        rcases fw with ⟨a, ha, hx, e⟩ | ⟨r, p, q, e, hx⟩
        · rw [← un'] at ha; obtain ⟨j, hj⟩ := mem_un.1 ha
          have zj := cell _ hj x hx; simp only [e] at zj
          have : i = j := by by_contra n; exact ap.dj i j x k n ⟨k.2, z⟩ zj
          subst this; exact .inl ⟨a, mem_fi.2 hj, hx, e⟩
        · refine .inr ⟨r, p, q, e, ?_⟩
          show stR (fi i (Tq ω')) (cut (Zq Z) i 0 ω.1.2.2) r x ≠ none
          rw [c1 i r p q]; unfold cut; rw [if_pos (by rw [e]; exact ⟨k.2, z⟩), un']; exact hx
    · refine cn_L.2 fun a ha => ?_
      rw [cf_al] at ha
      exact (cn_L (p := CnX nbr)).1 hc a (by rw [← un']; exact mem_un.2 ⟨i, mem_fi.1 ha⟩)
  · show mη (fun i => cut (Zq Z) i 0 ω.1.2.2) = ω.1.2.2
    obtain ⟨m1, m2⟩ := mη_cut (Y := Y) ap (ηs := fun i => cut (Zq Z) i 0 ω.1.2.2) fun i x hx => by by_contra z; exact hx (if_neg z)
    funext x
    by_cases hx : ω.1.2.2 x = none
    · rw [hx]; by_contra q; obtain ⟨i, z⟩ := m2 x q
      have a := congrFun (m1 i) x; rw [show cut (Zq Z) i 0 (mη _) x = _ from if_pos z] at a
      apply q; rw [← a]; show cut _ _ _ _ _ = none; unfold cut; rw [hx, ite_self]
    · obtain ⟨i, z⟩ := o0 x hx
      have a := congrFun (m1 i) x; rw [show cut (Zq Z) i 0 (mη _) x = _ from if_pos z] at a
      rw [← a]; exact if_pos z
/-- **splitting: uniqueness** -/
theorem be_inj (hJ : 0 < J) (hZ : Apt nbr Z) {ω ω' : OQ Y N} (h : ω ∈ GG nbr Z) (h' : ω' ∈ GG nbr Z) (e : be ω = be ω') : ω = ω' := by
  have r := (be_mem hJ hZ h).2; have r' := (be_mem hJ hZ h').2
  have m : ∀ {ω : OQ Y N}, ω ∈ GG nbr Z → ∀ i, ω.1.2.2 i = cut (Zq Z) i 0 (mη ω.1.2.2) := fun {ω} h => by
    refine (mη_cut hZ.t fun i x hx => ?_).1
    refine (foot_Zq (Z := Z) (h.2 i).1 (h.2 i).2.1.2 x 0).2 ⟨hJ, .inr ⟨0, le_rfl, Nat.cast_pos.2 hJ, Nat.floor_zero, ?_⟩⟩
    rw [stR_lt fun b hb => by obtain ⟨k, rfl⟩ := mem_cf.1 hb; exact ((h.2 i).1.1 k).1]; exact hx
  have ne : ∀ {ω : OQ Y N}, ω ∈ GG nbr Z → ∀ k, (Y.X (ω.1.2.1 k).1.1).Nonempty := fun {ω} h k => by
    have q : ((ω.2 k, (ω.1.2.1 k).1), (ω.1.2.1 k).2) ∈ Tq ω := List.mem_ofFn.2 ⟨k, rfl⟩
    exact ((cn_L (p := CnX nbr)).1 (h.2 (ω.1.2.1 k).2).2.2 _ (by rw [cf_al]; exact mem_fi.2 q)).1
  have m1 := m h; have m2 := m h'; have n1 := ne h
  have c1 := r.cell; have c2 := r'.cell
  clear m ne h h' r r'
  obtain ⟨⟨n, v, η⟩, u⟩ := ω; obtain ⟨⟨n', v', η'⟩, u'⟩ := ω'
  have e2 : mη η = mη η' := congrArg (fun ω : Y.Ω => ω.1.2.2) e
  have e3 := congrArg cf e
  have e3 := List.ofFn_inj'.1 e3
  obtain rfl : n = n' := congrArg Sigma.fst e3
  have e3 := eq_of_heq (Sigma.mk.inj_iff.1 e3).2
  obtain rfl : u = u' := funext fun k => congrArg Prod.fst (congrFun e3 k)
  have ev : ∀ k, (v k).1 = (v' k).1 := fun k => congrArg Prod.snd (congrFun e3 k)
  obtain rfl : η = η' := funext fun i => (m1 i).trans (by show cut _ i 0 (mη η) = _; rw [e2]; exact (m2 i).symm)
  obtain rfl : v = v' := funext fun k => Prod.ext (ev k) (by
    obtain ⟨x, hx⟩ := n1 k
    by_contra q
    refine hZ.t.dj _ _ x ⌊u k⌋₊ q (c1 ((u k, (v k).1), (v k).2) (List.mem_ofFn.2 ⟨k, rfl⟩) x hx) (c2 ((u k, (v' k).1), (v' k).2) (List.mem_ofFn.2 ⟨k, rfl⟩) x ?_)
    show x ∈ Y.X (v' k).1.1; rw [← ev k]; exact hx)
  rfl
lemma tl_eq {T T' : TL Y (Fin N)} (h : T.Pairwise fun a b => a.1.1 < b.1.1) (h' : T'.Pairwise fun a b => a.1.1 < b.1.1) (e : ∀ a, a ∈ T ↔ a ∈ T') : T = T' := by
  have nd : ∀ {T : TL Y (Fin N)}, (T.Pairwise fun a b => a.1.1 < b.1.1) → T.Nodup := fun h => h.imp fun {a b} l q => by rw [q] at l; exact lt_irrefl _ l
  exact FH.PD.perm_eq (r := fun a b : (ℝ × Y.V) × Fin N => a.1.1 < b.1.1) (fun a b p q => absurd (p.trans q) (lt_irrefl _)) ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 e) h h'
/-- the components determine the tagged configuration -/
theorem al_inj {ω ω' : OQ Y N} (h : ω.2 ∈ Simp ω.1.1 J) (h' : ω'.2 ∈ Simp ω'.1.1 J) (e : al ω = al ω') : ω = ω' := by
  refine Tq_ext (tl_eq (Tq_Af h).1.2 (Tq_Af h').1.2 fun a => ?_) (funext fun i => congrArg (fun f : Fin N → Y.Ω => (f i).1.2.2) e)
  have := congrArg (fun f : Fin N → Y.Ω => cf (f a.2)) e
  simp only [cf_al] at this
  rw [← Prod.mk.eta (p := a), ← mem_fi, this, mem_fi]
/-- families with distinct times come from a tagged configuration -/
theorem al_surj {ωs : Fin N → Y.Ω} (hs : ∀ i, (ωs i).2 ∈ Simp (ωs i).1.1 J) (hd : ∀ i j k l, i ≠ j → (ωs i).2 k ≠ (ωs j).2 l) : ∃ ω : OQ Y N, ω.2 ∈ Simp ω.1.1 J ∧ al ω = ωs := by
  classical
  let T0 : TL Y (Fin N) := (List.finRange N).flatMap fun i => (cf (ωs i)).map fun a => (a, i)
  have m0 : ∀ a, a ∈ T0 ↔ a.1 ∈ cf (ωs a.2) := fun a => by
    show a ∈ List.flatMap _ _ ↔ _; rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, -, h⟩; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; exact hb
    · intro h; exact ⟨a.2, List.mem_finRange _, List.mem_map.2 ⟨a.1, h, rfl⟩⟩
  have inj : ∀ a ∈ T0, ∀ b ∈ T0, a.1.1 = b.1.1 → a = b := fun a ha b hb e => by
    obtain ⟨a1, i⟩ := a; obtain ⟨b1, j⟩ := b
    have ha' : a1 ∈ cf (ωs i) := (m0 _).1 ha; have hb' : b1 ∈ cf (ωs j) := (m0 _).1 hb
    obtain ⟨k, hk⟩ := mem_cf.1 ha'; obtain ⟨l, hl⟩ := mem_cf.1 hb'
    subst hk; subst hl
    by_cases n : i = j
    · subst n; have : k = l := (hs i).2.injective e
      rw [this]
    · exact absurd e (hd i j k l n)
  have nd0 : T0.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => List.Nodup.map (fun a b h => congrArg Prod.fst h) ?_, (List.nodup_finRange N).imp fun {i j} n => ?_⟩
    · unfold cf; exact List.nodup_ofFn.2 fun k l h => (hs i).2.injective (congrArg Prod.fst h)
    · show List.Disjoint _ _
      intro a h1 h2; obtain ⟨b, _, rfl⟩ := List.mem_map.1 h1; obtain ⟨c, _, e⟩ := List.mem_map.1 h2; exact n (congrArg Prod.snd e).symm
  let T := T0.mergeSort fun a b => decide (a.1.1 ≤ b.1.1)
  have pm : T.Perm T0 := List.mergeSort_perm _ _
  have so : T.Pairwise fun a b => a.1.1 < b.1.1 := by
    have s := List.sorted_mergeSort (le := fun a b : (ℝ × Y.V) × Fin N => decide (a.1.1 ≤ b.1.1)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) T0
    refine (List.Pairwise.and_mem.1 ((pm.nodup_iff.2 nd0).and s)).imp fun {a b} h => ?_
    exact lt_of_le_of_ne (of_decide_eq_true h.2.2.2) fun e => h.2.2.1 (inj a (pm.mem_iff.1 h.1) b (pm.mem_iff.1 h.2.1) e)
  have tm : ∀ a ∈ T, 0 < a.1.1 ∧ a.1.1 < J := fun a ha => by
    obtain ⟨k, hk⟩ := mem_cf.1 ((m0 a).1 (pm.mem_iff.1 ha)); rw [hk]; exact (hs _).1 k
  refine ⟨ofT T fun i => (ωs i).1.2.2, ⟨fun k => tm _ (List.get_mem _ _), fun k l h => List.pairwise_iff_get.1 so k l h⟩, funext fun i => cf_ext ?_ rfl⟩
  rw [cf_al, Tq_of]
  have p1 : (fi i T).Pairwise fun a b => a.1 < b.1 := by unfold fi; rw [List.pairwise_map]; exact so.sublist List.filter_sublist
  have p2 : (cf (ωs i)).Pairwise fun a b => a.1 < b.1 := List.pairwise_ofFn.2 fun k l h => (hs i).2 h
  have nd : ∀ {L : List (ℝ × Y.V)}, (L.Pairwise fun a b => a.1 < b.1) → L.Nodup := fun h => h.imp fun {a b} l q => by rw [q] at l; exact lt_irrefl _ l
  refine FH.PD.perm_eq (r := fun a b : ℝ × Y.V => a.1 < b.1) (fun a b p q => absurd (p.trans q) (lt_irrefl _)) ((List.perm_ext_iff_of_nodup (nd p1) (nd p2)).2 fun a => ?_) p1 p2
  rw [mem_fi, pm.mem_iff, m0]
end
end FH.PE
#print axioms FH.PE.be_mem
#print axioms FH.PE.be_surj
#print axioms FH.PE.be_inj
#print axioms FH.PE.al_inj
#print axioms FH.PE.al_surj
