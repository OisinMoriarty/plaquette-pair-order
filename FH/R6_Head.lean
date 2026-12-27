/-
FH.R6_Head: **Lemma B.2, item 1** (`heads_le`): for a marked configuration all of whose letters have a NONZERO entry, the list `mkB` has at most `C_*(d_tot + T_f/τ) ≤ k_Z` edges, `C_* = 18`. Flow witness: FH.R6_Flw; vertical edges: `lev_card` (a level at which a site is failed belongs to a slab that is failed throughout, or to a vertex). For labels with a zero entry the count is not available (the divergence need not be a flow of size `d`); such configurations have the coefficient zero, so (C3) does not need it. No axioms, no `sorry`.
-/
import FH.R6_Flw
import FH.PB_Pref
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR FH.P Filter
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
section lev
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S} {J : ℕ} [NeZero J]
/-- the time at which the label of the slab `j` is read -/
def rdt (J : ℕ) (χ : Bool) (j : ℕ) : ℝ := if χ then (j : ℝ) else (((j + 1) % J : ℕ) : ℝ)
/-- a level whose slab has no vertex at `x` in its interior and on the side of reading -/
lemma lev_const {ω : Y.Ω} (hV : Valid true ω) (hS : ω.2 ∈ Simp ω.1.1 J) (χ : Bool) (x : S) (j : Fin J)
    (h : ∀ k, x ∈ Y.X (ω.1.2.1 k).1 → (if χ then ⌊ω.2 k⌋ = (j : ℕ) else ⌈ω.2 k⌉ = (j : ℕ) + 1) → False) {t : ℝ} (h0 : (j : ℕ) < t) (h1 : t < (j : ℕ) + 1) :
    stt ω (rdt J χ j) x = stt ω t x := by
  have hu := hS.2
  cases χ
  · -- the end of the slab
    have e : stt ω (((j : ℕ) + 1 : ℕ) : ℝ) x = stt ω t x := by
      refine stk_const _ _ x (Nt_mono _ (by push_cast; exact h1.le)) fun i a b hx => h i hx ?_
      have a := mt (lt_Nt hu t i).2 (not_lt.2 a); push_neg at a
      have b := (lt_Nt hu _ i).1 b
      rw [if_neg (by simp), Int.ceil_eq_iff]; push_cast at b ⊢; constructor <;> linarith
    unfold rdt; rw [if_neg (by simp)]
    by_cases hj : (j : ℕ) + 1 < J
    · rw [Nat.mod_eq_of_lt hj]; exact e
    · have hj : (j : ℕ) + 1 = J := by have := j.2; omega
      rw [← e, hj, Nat.mod_self]
      have n0 : Nt ω.2 ((0 : ℕ) : ℝ) = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ => by have := (hS.1 k).1; push_cast; exact not_le.2 this)
      have n1 : Nt ω.2 ((J : ℕ) : ℝ) = ω.1.1 := by
        unfold Nt; rw [Finset.filter_true_of_mem fun k _ => (hS.1 k).2.le, Finset.card_univ, Fintype.card_fin]
      have sm := hV.seam; rw [if_pos rfl] at sm
      unfold stt; rw [n0, n1, sm]; rfl
  · unfold rdt; rw [if_pos rfl]
    refine (stk_const _ _ x (Nt_mono _ h0.le) fun i a b hx => h i hx ?_).symm
    have a := mt (lt_Nt hu _ i).2 (not_lt.2 a); push_neg at a
    have b := (lt_Nt hu _ i).1 b
    rw [if_pos rfl, Int.floor_eq_iff]; push_cast; constructor <;> linarith
open Classical in
/-- **vertical steps** -/
theorem lev_card {ω : Y.Ω} (hV : Valid true ω) (hS : ω.2 ∈ Simp ω.1.1 J) (χ : Bool) :
    ((Finset.univ.filter fun c : S × Fin J => stt ω (rdt J χ c.2) c.1 ≠ none).card : ℝ) ≤ Tfail J ω + ∑ k, ((Y.X (ω.1.2.1 k).1).card : ℝ) := by
  set L := Finset.univ.filter fun c : S × Fin J => stt ω (rdt J χ c.2) c.1 ≠ none
  let T : Fin ω.1.1 → Fin J → Prop := fun k j => if χ then ⌊ω.2 k⌋ = (j : ℕ) else ⌈ω.2 k⌉ = (j : ℕ) + 1
  set A := L.filter fun c => ∃ k, c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ T k c.2 with hA
  set F := L.filter fun c => ¬ ∃ k, c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ T k c.2 with hF
  have split : L.card = A.card + F.card := (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have h1 : A.card ≤ ∑ k, (Y.X (ω.1.2.1 k).1).card := by
    have hsub : A ⊆ Finset.univ.biUnion fun k : Fin ω.1.1 => Finset.univ.filter fun c : S × Fin J => c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ T k c.2 := by
      intro c hc; obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hc).2
      exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_))
    refine Finset.card_le_card_of_injOn Prod.fst (fun c hc => (Finset.mem_filter.1 hc).2.1) fun a ha b hb hab => Prod.ext hab (Fin.ext ?_)
    have a1 := (Finset.mem_filter.1 ha).2.2; have b1 := (Finset.mem_filter.1 hb).2.2
    simp only [T] at a1 b1
    split_ifs at a1 b1 <;> omega
  have h3 : (F.card : ℝ) ≤ Tfail J ω := by
    have hfail : ∀ c ∈ F, ∀ t : ℝ, ((c.2 : ℕ) : ℝ) < t → t < ((c.2 : ℕ) : ℝ) + 1 → stt ω t c.1 ≠ none := fun c hc t h0 h1 => by
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      rw [← lev_const hV hS χ c.1 c.2 (fun k hk hk' => hc2 ⟨k, hk, hk'⟩) h0 h1]; exact (Finset.mem_filter.1 hc1).2
    have hint : ∀ a b, IntervalIntegrable (fun t => ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)) volume a b := fun a b => by
      refine (intervalIntegrable_const (c := (Fintype.card S : ℝ))).mono_fun
        (stt_meas ω fun η => ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      simp only [Real.norm_natCast]; exact_mod_cast Finset.card_le_univ _
    have su := slab_union one_pos J _ hint
    simp only [mul_one] at su
    unfold Tfail
    refine le_of_le_of_eq ?_ ((su.symm).trans ?_)
    rotate_left
    · congr!
    have h4 : (F.card : ℝ) = ∑ j : Fin J, ((F.filter fun c => c.2 = j).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [h4, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ t in (j : ℝ)..((j : ℝ)+1), ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)) J]
    refine Finset.sum_le_sum fun j _ => ?_
    have h5 : ((F.filter fun c => c.2 = j).card : ℝ) = ∫ _t in ((j:ℕ):ℝ)..(((j:ℕ):ℝ)+1), ((F.filter fun c => c.2 = j).card : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h5]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (intervalIntegrable_const) (hint _ _) fun t ht => ?_
    have : (F.filter fun c => c.2 = j).card ≤ (Finset.univ.filter fun x => stt ω t x ≠ none).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun c hc => ?_) fun a ha b hb hab => ?_
      · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfail c h6 t (by rw [h7]; exact ht.1) (by rw [h7]; exact ht.2)⟩
      · exact Prod.ext hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    exact_mod_cast this
  have h1' : (A.card : ℝ) ≤ ∑ k, ((Y.X (ω.1.2.1 k).1).card : ℝ) := by exact_mod_cast h1
  have : (L.card : ℝ) = A.card + F.card := by exact_mod_cast split
  linarith
end lev

section flw
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d]
lemma nu_rng (l : b.Λ) : -2 ≤ b.nu' l ∧ b.nu' l ≤ 6 := by
  obtain ⟨p, hp⟩ : ∃ p, b.u l p ≠ 0 := by by_contra h; push_neg at h; have := b.ortho l l; simp [h] at this
  have h := b.hnu l p hp
  have c1 : ∀ a : Loc, nup a ≤ 4 := fun a => (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have := c1 p.1; have := c1 p.2; omega
lemma n_rng (a a' : Letter) : (a.n - a'.n).natAbs ≤ 2 := by cases a <;> cases a' <;> decide
open Classical in
lemma flw_le {X : Finset (Sl d)} {δ : Sl d → ℤ} (φ : Bd (FHG.tor d) → ℤ) (h : ∀ e, φ e ≠ 0 → bfs e ∈ X ∧ bsn e ∈ X)
    (h' : ∀ x ∈ X, (∑ e, if bsn e = x then φ e else 0) - (∑ e, if bfs e = x then φ e else 0) = δ x) : flw d X δ ≤ ∑ e, (φ e).natAbs := by
  unfold flw; exact Nat.sInf_le ⟨φ, h, rfl, h'⟩
include hD
/-- **A.5(7)**: least flow and size of the set of a letter with a nonzero entry -/
theorem flow_le (l : Lt (FHG.tor d)) {β α : Sl d → b.Λ} (off : ∀ x, x ∉ l.X D → α x = b.lab .e ∧ β x = b.lab .e) (h : sit b (FHG.tor d) (l.mat D ε hor) β α ≠ 0) :
    flw d (l.X D) (fun x => b.nu' (β x) - b.nu' (α x) - l.src) ≤ l.deg ∧ (l.X D).card ≤ l.deg + 1 := by
  classical
  by_cases hl : Lt.np l
  · have h' := h
    unfold sit at h'; rw [Matrix.mul_apply] at h'
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have h1 := left_ne_zero_of_mul hq; rw [Matrix.mul_apply] at h1
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have m0 := right_ne_zero_of_mul hp
    obtain ⟨f, c⟩ := mat_f hD ε hor l hl
    have N : ∀ (γ : (FHG.tor d).V → b.Λ) (p), Um b (FHG.tor d) γ p ≠ 0 → ∀ x, b.nu' (γ x) = nup (p.1 x) + nup (p.2 x) - 2 := fun γ p hp x => by
      have h1 : b.u (γ x) (p.1 x, p.2 x) ≠ 0 := fun hx => hp (by unfold Um; rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero, star_zero])
      exact (b.hnu _ _ h1).symm
    have a1 := N β p (left_ne_zero_of_mul hp)
    have a2 := N α q fun e => right_ne_zero_of_mul hq (by rw [Matrix.conjTranspose_apply, e, star_zero])
    have s0 : l.src = 0 := by
      rcases l with a | p | e | p | p | p | p | p
      all_goals first | rfl | exact hl.elim
    obtain ⟨φ, b1, b2, b3⟩ := f p q m0
    refine ⟨(flw_le φ b1 fun x _ => ?_).trans b2, c fun z => m0 (by rw [z]; rfl)⟩
    refine Eq.trans ?_ ((b3 x).trans ?_)
    · unfold dv; congr!
    · rw [a1, a2, s0]; push_cast; ring
  · have u := let_up hD b ε hor l h
    rcases l with a | p | e | p | p | p | p | p
    all_goals first | exact absurd trivial hl | skip
    have hX : Lt.X D (.inr (.inr (.inr (.inr (.inr (.inl p))))) : Lt (FHG.tor d)) = {p.1} := rfl
    rw [hX] at off ⊢
    refine ⟨(flw_le (fun _ => 0) (fun e h => absurd rfl h) fun x hx => ?_).trans (Finset.sum_eq_zero fun _ _ => rfl).le |>.trans (Nat.zero_le _), by rw [Finset.card_singleton]; omega⟩
    rw [Finset.mem_singleton] at hx; subst hx
    have w : ∑ y : Sl d, (b.nu' (β y) - b.nu' (α y)) = b.nu' (β p.1) - b.nu' (α p.1) :=
      Finset.sum_eq_single p.1 (fun y _ hy => by have := off y (by rwa [Finset.mem_singleton]); rw [this.1, this.2, sub_self]) fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_sub_distrib] at w
    have u' : ∑ x : Sl d, b.nu' (β x) = ∑ x : Sl d, b.nu' (α x) + _ := u
    simp only [ite_self, Finset.sum_const_zero]; omega
end flw

section count
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
local notation "𝐘" => Ysy b ε hor d
include hD
open Classical in
/-- **Lemma B.2, item 1** -/
theorem heads_le (Z : Finset (Sl d × Fin J)) (θ : (𝐘).Ω) (χ : Bool) (hc : cfg b ε hor d J Z θ)
    (hn : ∀ k, sit b (FHG.tor d) ((θ.1.2.1 k).1.mat D ε hor) (θ.1.2.1 k).2.2 (θ.1.2.1 k).2.1 ≠ 0) :
    (((mkB b ε hor d J (θ, χ)).filter fun z => z.head = true).card : ℝ) ≤ kZ 18 1 J Z θ := by
  obtain ⟨hV, hS, -⟩ := hc
  let dg : Fin θ.1.1 → ℕ := fun k => (θ.1.2.1 k).1.deg
  let Xk : Fin θ.1.1 → Finset (Sl d) := fun k => (𝐘).X (θ.1.2.1 k).1
  let dnp (k : Fin θ.1.1) (x : Sl d) : ℤ := (b.prox ((θ.1.2.1 k).2.2 x)).n - (b.prox ((θ.1.2.1 k).2.1 x)).n - (θ.1.2.1 k).1.src
  let dna (k : Fin θ.1.1) (x : Sl d) : ℤ := b.nu' ((θ.1.2.1 k).2.2 x) - b.nu' ((θ.1.2.1 k).2.1 x) - (θ.1.2.1 k).1.src
  let st (x : Sl d) (j : ℤ) : RC d J := ((x, tj J (j - 1)), some 2)
  let L := Finset.univ.filter fun c : Sl d × Fin J => stt θ (rdt J χ c.2) c.1 ≠ none
  let P1 : Finset (MkB d J) := Finset.univ.biUnion fun k => (Xk k).biUnion fun x => (Finset.range (max 1 (dnp k x).natAbs)).image fun l => .ed (cellR (x, θ.2 k)) (3 * k, x, l) true
  let P2 : Finset (MkB d J) := Finset.univ.biUnion fun k => ((Xk k).filter fun x => ∀ x' ∈ Xk k, x ≤ x').biUnion fun x => (Finset.range (flw d (Xk k) (dna k) + (Xk k).card - 1)).image fun l => .ed (st x (lvl χ (θ.2 k))) (3 * k + 1, x, l) true
  let P3 : Finset (MkB d J) := L.biUnion fun c => (Finset.range 6).image fun l => .ed (c, none) (2, c.1, l) true
  have sub : (mkB b ε hor d J (θ, χ)).filter (fun z => z.head = true) ⊆ (P1 ∪ P2) ∪ P3 := fun z hz => by
    obtain ⟨h1, hh⟩ := Finset.mem_filter.1 hz
    unfold mkB at h1; dsimp only at h1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · refine Finset.mem_union_left _ ?_
      obtain ⟨k, -, h1⟩ := Finset.mem_biUnion.1 h1
      rw [dif_pos (show 0 < θ.2 k ∧ θ.2 k < J from hS.1 k)] at h1
      obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.1 h1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h1 | h1
          · rcases Finset.mem_insert.1 h1 with h1 | h1
            · subst h1; exact absurd hh (by simp [MkB.head])
            · rw [Finset.mem_singleton] at h1; subst h1; exact absurd hh (by simp [MkB.head])
          · obtain ⟨l, hl, h1⟩ := Finset.mem_biUnion.1 h1
            rcases Finset.mem_insert.1 h1 with h1 | h1
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨l, hl, h1.symm⟩⟩⟩)
            · rw [Finset.mem_singleton] at h1; subst h1; exact absurd hh (by simp [MkB.head])
        · split_ifs at h1 with hm
          · obtain ⟨l, hl, h1⟩ := Finset.mem_image.1 h1
            exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨hx, hm⟩, Finset.mem_image.2 ⟨l, hl, h1⟩⟩⟩)
          · simp at h1
      · obtain ⟨l, -, h1⟩ := Finset.mem_image.1 h1; subst h1; exact absurd hh (by simp [MkB.head])
    · refine Finset.mem_union_right _ ?_
      obtain ⟨c, -, h1⟩ := Finset.mem_biUnion.1 h1
      by_cases ho : stt θ (rdt J χ c.2) c.1 = none
      · rw [if_pos (show stt θ (if χ = true then ((c.2 : ℕ) : ℝ) else ((((c.2 : ℕ) + 1) % J : ℕ) : ℝ)) c.1 = none from ho)] at h1; simp at h1
      · rw [if_neg (show ¬ stt θ (if χ = true then ((c.2 : ℕ) : ℝ) else ((((c.2 : ℕ) + 1) % J : ℕ) : ℝ)) c.1 = none from ho)] at h1
        rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_insert.1 h1 with h1 | h1
          · subst h1; exact absurd hh (by simp [MkB.head])
          · rw [Finset.mem_singleton] at h1; subst h1; exact absurd hh (by simp [MkB.head])
        · obtain ⟨l, hl, h1⟩ := Finset.mem_biUnion.1 h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1 | h1
          · refine Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩, Finset.mem_image.2 ⟨l, ?_, h1.symm⟩⟩
            rw [Finset.mem_range] at hl ⊢
            refine lt_of_lt_of_le hl (max_le (by norm_num) ?_)
            generalize stt θ _ c.1 = o
            rcases o with _ | i
            · show (0:ℤ).natAbs ≤ 6; norm_num
            · have := nu_rng b i; show (b.nu' i).natAbs ≤ 6; omega
          · subst h1; exact absurd hh (by simp [MkB.head])
          · subst h1; exact absurd hh (by simp [MkB.head])
  have FL := fun k => flow_le hD b ε hor (θ.1.2.1 k).1 (hV.off k) (hn k)
  have d1 : ∀ k, 1 ≤ dg k := fun k => (FH.PC.X_facts (D := D) (θ.1.2.1 k).1).2.2
  have xd : ∀ k, (Xk k).card ≤ dg k + 1 := fun k => (FL k).2
  -- spokes
  have c1 : P1.card ≤ ∑ k, 4 * dg k := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    have : ∀ x ∈ Xk k, ((Finset.range (max 1 (dnp k x).natAbs)).image fun l => (MkB.ed (cellR (x, θ.2 k)) (3 * k, x, l) true : MkB d J)).card ≤ 2 + (θ.1.2.1 k).1.src.natAbs := fun x _ => by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      have := n_rng (b.prox ((θ.1.2.1 k).2.2 x)) (b.prox ((θ.1.2.1 k).2.1 x))
      refine max_le (by omega) ?_
      show ((b.prox ((θ.1.2.1 k).2.2 x)).n - (b.prox ((θ.1.2.1 k).2.1 x)).n - (θ.1.2.1 k).1.src).natAbs ≤ _
      omega
    refine (Finset.card_biUnion_le_card_mul _ _ _ this).trans ?_
    have a := xd k; have a' := d1 k
    have key : ∀ l : Lt (FHG.tor d), (l.X D).card ≤ l.deg + 1 → 1 ≤ l.deg → (l.X D).card * (2 + l.src.natAbs) ≤ 4 * l.deg := fun l a a' => by
      by_cases h : l.src = 0
      · rw [h]; show _ * 2 ≤ _; omega
      · rcases l with q | p | e | p | p | p | p | p
        all_goals first | exact absurd rfl h | skip
        have : Lt.X D (.inr (.inr (.inr (.inr (.inr (.inl p))))) : Lt (FHG.tor d)) = {p.1} := rfl
        rw [this, Finset.card_singleton]
        show 1 * (2 + (if p.2 = true then (1:ℤ) else -1).natAbs) ≤ 4 * 2
        split_ifs <;> decide
    exact key _ a a'
  -- space
  have c2 : P2.card ≤ ∑ k, 2 * dg k := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    have o : ((Xk k).filter fun x => ∀ x' ∈ Xk k, x ≤ x').card ≤ 1 := Finset.card_le_one.2 fun x hx y hy =>
      le_antisymm ((Finset.mem_filter.1 hx).2 y (Finset.mem_filter.1 hy).1) ((Finset.mem_filter.1 hy).2 x (Finset.mem_filter.1 hx).1)
    refine (Finset.card_biUnion_le_card_mul _ _ (2 * dg k) fun x _ => Finset.card_image_le.trans ?_).trans ((Nat.mul_le_mul_right _ o).trans (by rw [one_mul]))
    rw [Finset.card_range]
    have a := xd k; have f : flw d (Xk k) (dna k) ≤ dg k := (FL k).1
    omega
  -- time
  have c3 : P3.card ≤ L.card * 6 := Finset.card_biUnion_le_card_mul _ _ _ fun c _ => Finset.card_image_le.trans (by rw [Finset.card_range])
  have lv := lev_card hV hS χ
  have sX : ∑ k, (((𝐘).X (θ.1.2.1 k).1).card : ℝ) ≤ 2 * ∑ k, (dg k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    have a := xd k; have a' := d1 k
    have : (Xk k).card ≤ 2 * dg k := by omega
    exact_mod_cast this
  have dt : (dtot θ : ℝ) = ∑ k, (dg k : ℝ) := by unfold dtot; push_cast; rfl
  have tot : (((mkB b ε hor d J (θ, χ)).filter fun z => z.head = true).card : ℝ) ≤ P1.card + P2.card + P3.card := by
    exact_mod_cast (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have c1' : (P1.card : ℝ) ≤ 4 * ∑ k, (dg k : ℝ) := by rw [← Finset.mul_sum] at c1; exact_mod_cast c1
  have c2' : (P2.card : ℝ) ≤ 2 * ∑ k, (dg k : ℝ) := by rw [← Finset.mul_sum] at c2; exact_mod_cast c2
  have c3' : (P3.card : ℝ) ≤ L.card * 6 := by exact_mod_cast c3
  have lv' : (L.card : ℝ) ≤ Tfail J θ + ∑ k, (((𝐘).X (θ.1.2.1 k).1).card : ℝ) := by convert lv
  have ce : (18 * (dtot θ + Tfail (J * 1) θ / 1) : ℝ) ≤ kZ 18 1 J Z θ := by
    unfold kZ; have := Int.le_ceil (18 * (dtot θ + Tfail (J * 1) θ / 1) : ℝ); have : (0:ℝ) ≤ Z.card := Nat.cast_nonneg _; linarith
  have tf := Tfail_nonneg (β := (J : ℝ)) (Nat.cast_nonneg _) θ
  rw [mul_one, div_one, dt] at ce
  linarith
end count
end FH.R6
#print axioms FH.R6.heads_le
