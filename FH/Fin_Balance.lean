/-
FH.Fin_Balance: the balance steps of D.17'' (lines 3427–3429) and of D.17 (lines 3446–3450). 
Cells are vertices, internal faces are edges, faces with given data enter only through a demand at each cell.
-/
import FH.Fin_Flow
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset
namespace FH.Fin
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ## Balance on a connected graph of cells -/

/-- Integer demands with zero sum, real targets `a` on the faces: an exactly balanced integer flow within
`1 + ∑ |residual|` of the targets ("correct along a tree, round", D.6(1)). -/
theorem balance {S : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt)
    (d : V → ℤ) (hd : ∑ v ∈ S, d v = 0) (a : E → ℝ) :
    ∃ f : E → ℤ, (∀ v ∈ S, dv T src tgt f v = d v) ∧
      ∀ e ∈ T, |(f e : ℝ) - a e| ≤ 1 + ∑ v ∈ S, |(d v : ℝ) - dv T src tgt a v| := by
  have h0 : ∑ v ∈ S, ((d v : ℝ) - dv T src tgt a v) = 0 := by
    rw [sum_sub_distrib, sum_dv h.hs h.ht]
    have : ((∑ v ∈ S, d v : ℤ) : ℝ) = 0 := by rw [hd]; simp
    push_cast at this; simpa using this
  obtain ⟨t, ht1, ht2⟩ := tree_correction h _ h0
  have hdiv : ∀ v ∈ S, dv T src tgt (fun e => a e + t e) v = d v := fun v hv => by
    rw [dv_add, ht1 v hv]; ring
  obtain ⟨f, hf1, hf2⟩ := D_6_1 T src tgt (fun e => a e + t e) (fun v => by
    by_cases hv : v ∈ S
    · exact ⟨d v, (hdiv v hv).symm⟩
    · have h1 : ({e ∈ T | src e = v} : Finset E) = ∅ := filter_eq_empty_iff.2 fun e he h' => hv (h' ▸ h.hs e he)
      have h2 : ({e ∈ T | tgt e = v} : Finset E) = ∅ := filter_eq_empty_iff.2 fun e he h' => hv (h' ▸ h.ht e he)
      exact ⟨0, by simp [dv, h1, h2]⟩)
  refine ⟨f, fun v hv => by exact_mod_cast (hf2 v).trans (hdiv v hv), fun e he => ?_⟩
  have h1 := abs_sub_le_one_of_floor_or_ceil (hf1 e he)
  have h2 := ht2 e
  calc |(f e : ℝ) - a e| = |((f e : ℝ) - (a e + t e)) + t e| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem parity_balance {S : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt)
    (d : V → ZMod 2) (hd : ∑ v ∈ S, d v = 0) :
    ∃ b : E → ZMod 2, ∀ v ∈ S, dv T src tgt b v = d v := by
  obtain ⟨T', _, _, h3⟩ := D_6_2 h
  obtain ⟨b, _, hb⟩ := h3 d hd
  refine ⟨b, fun v hv => ?_⟩
  have h5 : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [dv, h5, hb v hv]

/-! ## D.17'': first layer, forced lids, second layer -/

/-- First layer `F` of a cell complex `(S,T)`: each first-layer cell has a lid, an internal face to a cell
outside `F`; the remaining cells with the faces between them form a connected graph. -/
structure Layered (S F : Finset V) (T : Finset E) (src tgt : E → V) (lid : V → E) : Prop where
  hs : ∀ e ∈ T, src e ∈ S
  ht : ∀ e ∈ T, tgt e ∈ S
  hF : F ⊆ S
  lidT : ∀ c ∈ F, lid c ∈ T
  lid : ∀ c ∈ F, (src (lid c) = c ∧ tgt (lid c) ∉ F) ∨ (tgt (lid c) = c ∧ src (lid c) ∉ F)
  conn : Conn (S \ F) {e ∈ T | src e ∉ F ∧ tgt e ∉ F} src tgt

/-- an internal face of the first layer which is not a lid ("tangential") -/
def Tang (F : Finset V) (T : Finset E) (src tgt : E → V) (lid : V → E) (e : E) : Prop :=
  e ∈ T ∧ (src e ∈ F ∨ tgt e ∈ F) ∧ ∀ c ∈ F, lid c ≠ e

section layered
variable {S F : Finset V} {T : Finset E} {src tgt : E → V} {lid : V → E}

theorem Layered.lid_unique (h : Layered S F T src tgt lid) {c c' : V} (hc : c ∈ F) (hc' : c' ∈ F)
    (hend : src (lid c') = c ∨ tgt (lid c') = c) : c' = c := by
  rcases h.lid c' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hend with h3 | h3
  · exact h1.symm.trans h3
  · exact absurd (h3 ▸ hc) h2
  · exact absurd (h3 ▸ hc) h2
  · exact h1.symm.trans h3

/-- a change of value on one face changes the divergence at a cell where it is the only change -/
theorem dv_one {A : Type*} [AddCommGroup A] {f g : E → A} {e₀ : E} (he : e₀ ∈ T) (v : V)
    (h : ∀ e ∈ T, e ≠ e₀ → (src e = v ∨ tgt e = v) → f e = g e) :
    dv T src tgt f v = dv T src tgt g v +
      ((if src e₀ = v then f e₀ - g e₀ else 0) - (if tgt e₀ = v then f e₀ - g e₀ else 0)) := by
  have key : ∀ p : E → V, (p = src ∨ p = tgt) → ∑ e ∈ T with p e = v, f e =
      ∑ e ∈ T with p e = v, g e + (if p e₀ = v then f e₀ - g e₀ else 0) := by
    intro p hp
    have hk : ∀ e ∈ T, e ≠ e₀ → p e = v → f e = g e := fun e he hne hv =>
      h e he hne (by rcases hp with rfl | rfl <;> simp [hv])
    split
    · next hv =>
      have hm : e₀ ∈ ({e ∈ T | p e = v} : Finset E) := mem_filter.2 ⟨he, hv⟩
      rw [← add_sum_erase _ _ hm, ← add_sum_erase _ g hm]
      rw [sum_congr rfl fun e he' => hk e (mem_filter.1 (mem_erase.1 he').2).1 (mem_erase.1 he').1
        (mem_filter.1 (mem_erase.1 he').2).2]
      abel
    · next hv =>
      rw [add_zero]
      exact sum_congr rfl fun e he' => hk e (mem_filter.1 he').1
        (by rintro rfl; exact hv (mem_filter.1 he').2) (mem_filter.1 he').2
  unfold dv
  rw [key src (Or.inl rfl), key tgt (Or.inr rfl)]
  abel

open Classical in
/-- **The lids are forced, and the residuals of the second layer add up to zero.** Any coefficients `A`
(counts: `ℤ`, parities: `ZMod 2`), any values `τ` on the tangential faces, any demand with zero total. -/
theorem forced_lids {A : Type*} [AddCommGroup A] (h : Layered S F T src tgt lid)
    (d : V → A) (hd : ∑ v ∈ S, d v = 0) (τ : E → A) :
    ∃ f₀ : E → A, (∀ e, Tang F T src tgt lid e → f₀ e = τ e) ∧ (∀ c ∈ F, dv T src tgt f₀ c = d c) ∧
      (∀ e ∈ T, src e ∉ F → tgt e ∉ F → f₀ e = 0) ∧
      (∑ v ∈ S \ F, (d v - dv T src tgt f₀ v) = 0) ∧
      ∀ f : E → A, (∀ e, Tang F T src tgt lid e → f e = τ e) → (∀ c ∈ F, dv T src tgt f c = d c) →
        ∀ c ∈ F, f (lid c) = f₀ (lid c) := by
  let τ₀ : E → A := fun e => if Tang F T src tgt lid e then τ e else 0
  let val : V → A := fun c => if src (lid c) = c then d c - dv T src tgt τ₀ c else -(d c - dv T src tgt τ₀ c)
  let f₀ : E → A := fun e => if hh : ∃ c ∈ F, lid c = e then val hh.choose else τ₀ e
  have hlid : ∀ c ∈ F, f₀ (lid c) = val c := by
    intro c hc
    have hh : ∃ c' ∈ F, lid c' = lid c := ⟨c, hc, rfl⟩
    have h1 := hh.choose_spec
    have : hh.choose = c := h.lid_unique hc h1.1 (by
      rw [h1.2]; rcases h.lid c hc with h2 | h2
      · exact Or.inl h2.1
      · exact Or.inr h2.1)
    simp only [f₀, dif_pos hh, this]
  have hnl : ∀ e, (∀ c ∈ F, lid c ≠ e) → f₀ e = τ₀ e := fun e he => by
    have : ¬ ∃ c ∈ F, lid c = e := by push_neg; exact he
    simp only [f₀, dif_neg this]
  have hbal : ∀ c ∈ F, dv T src tgt f₀ c = d c := by
    intro c hc
    rw [dv_one (g := τ₀) (h.lidT c hc) c]
    · have hz : τ₀ (lid c) = 0 := by
        have : ¬ Tang F T src tgt lid (lid c) := fun ht => ht.2.2 c hc rfl
        simp [τ₀, this]
      rw [hlid c hc, hz, sub_zero]
      rcases h.lid c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 : tgt (lid c) ≠ c := fun h' => h2 (h'.symm ▸ hc)
        simp [val, h1, h3]
      · have h3 : src (lid c) ≠ c := fun h' => h2 (h'.symm ▸ hc)
        simp [val, h1, h3]
    · intro e _ hne hend
      refine hnl e fun c' hc' hl => hne ?_
      subst hl
      rw [h.lid_unique hc hc' hend]
  refine ⟨f₀, fun e he => ?_, hbal, fun e he h1 h2 => ?_, ?_, ?_⟩
  · rw [hnl e he.2.2]; simp [τ₀, he]
  · have h3 : ¬ Tang F T src tgt lid e := fun ht => ht.2.1.elim h1 h2
    rw [hnl e ?_]
    · simp [τ₀, h3]
    · rintro c hc rfl
      rcases h.lid c hc with h4 | h4
      · exact h1 (h4.1.symm ▸ hc)
      · exact h2 (h4.1.symm ▸ hc)
  · have h1 : ∑ v ∈ S, (d v - dv T src tgt f₀ v) = 0 := by
      rw [sum_sub_distrib, hd, sum_dv h.hs h.ht, sub_zero]
    rw [← sum_sdiff h.hF, sum_eq_zero (s := F) fun c hc => by rw [hbal c hc, sub_self], add_zero] at h1
    exact h1
  · intro f hf1 hf2 c hc
    have h1 := dv_one (f := f) (g := f₀) (h.lidT c hc) c (src := src) (tgt := tgt) (by
      intro e he hne hend
      have ht : Tang F T src tgt lid e := by
        refine ⟨he, hend.imp (fun h' => by rw [h']; exact hc) (fun h' => by rw [h']; exact hc), fun c' hc' hl => hne ?_⟩
        subst hl; rw [h.lid_unique hc hc' hend]
      rw [hf1 e ht, hnl e ht.2.2]; simp [τ₀, ht])
    rw [hf2 c hc, hbal c hc] at h1
    rcases h.lid c hc with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : tgt (lid c) ≠ c := fun h' => h3 (h'.symm ▸ hc)
      simp only [h2, h4, if_true, if_false, sub_zero] at h1
      exact sub_eq_zero.1 (left_eq_add.1 h1)
    · have h4 : src (lid c) ≠ c := fun h' => h3 (h'.symm ▸ hc)
      simp only [h2, h4, if_true, if_false, zero_sub] at h1
      exact sub_eq_zero.1 (neg_eq_zero.1 (left_eq_add.1 h1))

/-- adding a flow that lives on the second layer -/
theorem dv_second {A : Type*} [AddCommGroup A] (g : E → A) (v : V) :
    dv T src tgt (fun e => if src e ∉ F ∧ tgt e ∉ F then g e else 0) v =
      dv {e ∈ T | src e ∉ F ∧ tgt e ∉ F} src tgt g v := by
  rw [dv_sub (filter_subset (fun e => src e ∉ F ∧ tgt e ∉ F) T)
    (fun e he hn => if_neg fun hc => hn (mem_filter.2 ⟨he, hc⟩))]
  exact dv_congr (fun e he => if_pos (mem_filter.1 he).2) v

/-- **D.17'', exact balance** (line 3429). `d`, `π` are the demands of count and parity from the faces with
given data (core contacts and faces of the box); they have zero sum. `τ`, `τp` are the values given to the
tangential faces of the first layer, `a` the real targets of the internal faces of the second layer. Then
there are integers and bits on all internal faces with every cell exactly balanced and even, equal to `τ, τp` on
the tangential faces, and within `1 +` the sum of the residuals of `a` elsewhere. The residual of `a` at `v`
contains the lids, whose values are those of `f`. -/
theorem D_17pp_balance (h : Layered S F T src tgt lid) (d : V → ℤ) (hd : ∑ v ∈ S, d v = 0)
    (π : V → ZMod 2) (hπ : ∑ v ∈ S, π v = 0) (τ : E → ℤ) (τp : E → ZMod 2) (a : E → ℝ) :
    ∃ (f : E → ℤ) (b : E → ZMod 2), (∀ v ∈ S, dv T src tgt f v = d v) ∧ (∀ v ∈ S, dv T src tgt b v = π v) ∧
      (∀ e, Tang F T src tgt lid e → f e = τ e ∧ b e = τp e) ∧
      ∀ e ∈ T, src e ∉ F → tgt e ∉ F → |(f e : ℝ) - a e| ≤ 1 + ∑ v ∈ S \ F,
        |(d v : ℝ) - dv T src tgt (fun e => if src e ∉ F ∧ tgt e ∉ F then a e else (f e : ℝ)) v| := by
  obtain ⟨f₀, h1, h2, h3, h4, _⟩ := forced_lids h d hd τ
  obtain ⟨b₀, p1, p2, p3, p4, _⟩ := forced_lids h π hπ τp
  obtain ⟨g, g1, g2⟩ := balance h.conn _ h4 a
  obtain ⟨q, q1⟩ := parity_balance h.conn _ p4
  have gen : ∀ {A : Type} [AddCommGroup A] (x₀ y : E → A) (D : V → A), (∀ c ∈ F, dv T src tgt x₀ c = D c) →
      (∀ v ∈ S \ F, dv {e ∈ T | src e ∉ F ∧ tgt e ∉ F} src tgt y v = D v - dv T src tgt x₀ v) →
      ∀ v ∈ S, dv T src tgt (fun e => x₀ e + if src e ∉ F ∧ tgt e ∉ F then y e else 0) v = D v := by
    intro A _ x₀ y D hx hy v hv
    rw [dv_add, dv_second]
    by_cases hvF : v ∈ F
    · have e1 : ({e ∈ {e ∈ T | src e ∉ F ∧ tgt e ∉ F} | src e = v} : Finset E) = ∅ :=
        filter_eq_empty_iff.2 fun e he hc => (mem_filter.1 he).2.1 (hc.symm ▸ hvF)
      have e2 : ({e ∈ {e ∈ T | src e ∉ F ∧ tgt e ∉ F} | tgt e = v} : Finset E) = ∅ :=
        filter_eq_empty_iff.2 fun e he hc => (mem_filter.1 he).2.2 (hc.symm ▸ hvF)
      rw [hx v hvF, dv, e1, e2]; simp
    · rw [hy v (mem_sdiff.2 ⟨hv, hvF⟩)]; abel
  refine ⟨fun e => f₀ e + if src e ∉ F ∧ tgt e ∉ F then g e else 0,
    fun e => b₀ e + if src e ∉ F ∧ tgt e ∉ F then q e else 0, gen f₀ g d h2 g1, gen b₀ q π p2 q1,
    fun e he => ?_, fun e he hs ht => ?_⟩
  · have : ¬ (src e ∉ F ∧ tgt e ∉ F) := fun hc => he.2.1.elim hc.1 hc.2
    simp only [this, if_false, add_zero]; exact ⟨h1 e he, p1 e he⟩
  · have hst : src e ∉ F ∧ tgt e ∉ F := ⟨hs, ht⟩
    have := g2 e (mem_filter.2 ⟨he, hst⟩)
    simp only [hst, if_true, h3 e he hs ht, zero_add]
    refine this.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun v _ => ?_
    congr 1
    have e1 : dv T src tgt (fun e => if src e ∉ F ∧ tgt e ∉ F then a e else
        ((f₀ e + if src e ∉ F ∧ tgt e ∉ F then g e else 0 : ℤ) : ℝ)) v =
        dv T src tgt (fun e => (f₀ e : ℝ) + if src e ∉ F ∧ tgt e ∉ F then a e else 0) v := by
      refine dv_congr (fun e' he' => ?_) v
      by_cases hc : src e' ∉ F ∧ tgt e' ∉ F
      · simp only [hc, if_true, h3 e' he' hc.1 hc.2]; simp
      · simp only [hc, if_false]; simp
    rw [e1, dv_add, dv_second, dv_cast]
    push_cast; ring
end layered

/-! ## The two-step balance of D.17 -/

/-- total outflow of a set of cells = signed sum over the faces leaving it -/
theorem outflow {A : Type*} [AddCommGroup A] (F : Finset V) (T : Finset E) (src tgt : E → V) (f : E → A) :
    ∑ v ∈ F, dv T src tgt f v =
      ∑ e ∈ T with ¬ (src e ∈ F ↔ tgt e ∈ F), if src e ∈ F then f e else - f e := by
  have key : ∀ p : E → V, ∑ v ∈ F, ∑ e ∈ T with p e = v, f e = ∑ e ∈ T, if p e ∈ F then f e else 0 := by
    intro p
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (s := {e ∈ T | p e ∈ F}) (t := F) (g := p)
      (fun e he => (mem_filter.1 he).2)]
    refine sum_congr rfl fun v hv => sum_congr ?_ fun _ _ => rfl
    ext e; simp only [mem_filter]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hv⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
  simp only [dv, sum_sub_distrib]
  rw [key src, key tgt, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : src e ∈ F <;> by_cases h2 : tgt e ∈ F <;> simp [h1, h2]

/-- a face between the first layer and the inner cells -/
def isLid (F : Finset V) (src tgt : E → V) (e : E) : Prop := ¬ (src e ∈ F ↔ tgt e ∈ F)

/-- Whatever the reassignment `ρ` of the units crossing the lids to inner cells, the inherited totals add up to
zero. `val x` is what the unit `x` brings to the inner box; the units on the lid `e` add up to the value of `e`. -/
theorem inherited_zero {A : Type*} [AddCommGroup A] {S F : Finset V} {T : Finset E} {src tgt : E → V}
    (hF : F ⊆ S) (d : V → A) (hd : ∑ v ∈ S, d v = 0) (hdF : ∀ v ∈ S, v ∉ F → d v = 0)
    (f : E → A) (hf : ∀ v ∈ F, dv T src tgt f v = d v)
    {X W : Type*} [DecidableEq W] (xs : Finset X) (lidOf : X → E) (val : X → A)
    (hl : ∀ x ∈ xs, lidOf x ∈ T ∧ isLid F src tgt (lidOf x))
    (hval : ∀ e ∈ T, isLid F src tgt e → ∑ x ∈ xs with lidOf x = e, val x = if src e ∈ F then f e else - f e)
    (S₂ : Finset W) (ρ : X → W) (hρ : ∀ x ∈ xs, ρ x ∈ S₂) :
    ∑ w ∈ S₂, ∑ x ∈ xs with ρ x = w, val x = 0 := by
  have hl' : ∀ x ∈ xs, lidOf x ∈ T ∧ ¬ (src (lidOf x) ∈ F ↔ tgt (lidOf x) ∈ F) := hl
  have hval' : ∀ e ∈ T, ¬ (src e ∈ F ↔ tgt e ∈ F) →
    ∑ x ∈ xs with lidOf x = e, val x = if src e ∈ F then f e else - f e := hval
  rw [sum_fiberwise_of_maps_to hρ,
    ← sum_fiberwise_of_maps_to (t := {e ∈ T | ¬ (src e ∈ F ↔ tgt e ∈ F)}) (g := lidOf)
      (fun x hx => mem_filter.2 (hl' x hx)),
    sum_congr rfl (g := fun e => if src e ∈ F then f e else - f e)
      (fun e he => hval' e (mem_filter.1 he).1 (mem_filter.1 he).2), ← outflow,
    sum_congr rfl hf]
  rw [← sum_sdiff hF, sum_eq_zero fun v hv => hdF v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2, zero_add] at hd
  exact hd

/-- **D.17, two-step balance** (lines 3446–3450). Old grid `(S,T)`, first layer `F` containing every cell with a
face on the wall; `d`, `π` the demands of the record, added actions included (they vanish off `F`, their sums are
`-m_Q = 0` and the even total parity). Step 1 gives balanced values `f₁, b₁` on the old grid. For *every* set of
crossings realising the lids and *every* map `ρ` to cells of a connected inner graph `(S₂,T₂)`, step 2 gives
values with each inner cell exactly balanced and even against what it inherits. -/
theorem D_17_balance {S F : Finset V} {T : Finset E} {src tgt : E → V} (h : Conn S T src tgt) (hF : F ⊆ S)
    (d : V → ℤ) (hd : ∑ v ∈ S, d v = 0) (hdF : ∀ v ∈ S, v ∉ F → d v = 0)
    (π : V → ZMod 2) (hπ : ∑ v ∈ S, π v = 0) (hπF : ∀ v ∈ S, v ∉ F → π v = 0) (a : E → ℝ) :
    ∃ (f₁ : E → ℤ) (b₁ : E → ZMod 2),
      (∀ v ∈ S, dv T src tgt f₁ v = d v) ∧ (∀ v ∈ S, dv T src tgt b₁ v = π v) ∧
      (∀ e ∈ T, |(f₁ e : ℝ) - a e| ≤ 1 + ∑ v ∈ S, |(d v : ℝ) - dv T src tgt a v|) ∧
      ∀ {X W E₂ : Type} [DecidableEq W] [DecidableEq E₂] (xs : Finset X) (lidOf : X → E)
        (val : X → ℤ) (par : X → ZMod 2) (S₂ : Finset W) (T₂ : Finset E₂) (src₂ tgt₂ : E₂ → W)
        (ρ : X → W) (a₂ : E₂ → ℝ),
        (∀ x ∈ xs, lidOf x ∈ T ∧ isLid F src tgt (lidOf x)) →
        (∀ e ∈ T, isLid F src tgt e →
          ∑ x ∈ xs with lidOf x = e, val x = (if src e ∈ F then f₁ e else - f₁ e) ∧
          ∑ x ∈ xs with lidOf x = e, par x = b₁ e) →
        Conn S₂ T₂ src₂ tgt₂ → (∀ x ∈ xs, ρ x ∈ S₂) →
        (∑ w ∈ S₂, ∑ x ∈ xs with ρ x = w, val x = 0) ∧ (∑ w ∈ S₂, ∑ x ∈ xs with ρ x = w, par x = 0) ∧
        ∃ (f₂ : E₂ → ℤ) (b₂ : E₂ → ZMod 2),
          (∀ w ∈ S₂, dv T₂ src₂ tgt₂ f₂ w = ∑ x ∈ xs with ρ x = w, val x) ∧
          (∀ w ∈ S₂, dv T₂ src₂ tgt₂ b₂ w = ∑ x ∈ xs with ρ x = w, par x) ∧
          ∀ e ∈ T₂, |(f₂ e : ℝ) - a₂ e| ≤ 1 + ∑ w ∈ S₂,
            |((∑ x ∈ xs with ρ x = w, val x : ℤ) : ℝ) - dv T₂ src₂ tgt₂ a₂ w| := by
  obtain ⟨f₁, h1, h2⟩ := balance h d hd a
  obtain ⟨b₁, h3⟩ := parity_balance h π hπ
  refine ⟨f₁, b₁, h1, h3, h2, ?_⟩
  intro X W E₂ _ _ xs lidOf val par S₂ T₂ src₂ tgt₂ ρ a₂ hl hv hc hρ
  have z1 := inherited_zero hF d hd hdF f₁ (fun v hv => h1 v (hF hv)) xs lidOf val hl
    (fun e he hh => (hv e he hh).1) S₂ ρ hρ
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have z2 := inherited_zero hF π hπ hπF b₁ (fun v hv => h3 v (hF hv)) xs lidOf par hl
    (fun e he hh => by rw [(hv e he hh).2, hneg, ite_self]) S₂ ρ hρ
  obtain ⟨f₂, k1, k2⟩ := balance hc _ z1 a₂
  obtain ⟨b₂, k3⟩ := parity_balance hc _ z2
  exact ⟨z1, z2, f₂, b₂, k1, k3, k2⟩

/-! ## The actual graphs of cells -/

abbrev C3 := ℤ × ℤ × ℤ
abbrev F3 := Fin 3 × C3
/-- neighbour in the positive direction `i` -/
def up (i : Fin 3) (c : C3) : C3 :=
  match i with | 0 => (c.1 + 1, c.2.1, c.2.2) | 1 => (c.1, c.2.1 + 1, c.2.2) | 2 => (c.1, c.2.1, c.2.2 + 1)
def fsrc (e : F3) : C3 := e.2
def ftgt (e : F3) : C3 := up e.1 e.2
/-- faces between two cells of `S` -/
def faces (S : Finset C3) : Finset F3 := (univ ×ˢ S).filter fun e => ftgt e ∈ S

theorem mem_faces {S : Finset C3} {e : F3} : e ∈ faces S ↔ fsrc e ∈ S ∧ ftgt e ∈ S := by
  simp [faces, fsrc]

abbrev Joined (S : Finset C3) := Relation.ReflTransGen (Step (faces S) fsrc ftgt)

theorem Joined.symm {S : Finset C3} {u v : C3} (h : Joined S u v) : Joined S v u := by
  refine Relation.ReflTransGen.symmetric ?_ h
  rintro x y ⟨e, he, h⟩
  exact ⟨e, he, h.symm⟩

theorem line {S : Finset C3} (i : Fin 3) (p : ℤ → C3) (hp : ∀ t, p (t + 1) = up i (p t)) (a b : ℤ)
    (h : ∀ t, min a b ≤ t → t ≤ max a b → p t ∈ S) : Joined S (p a) (p b) := by
  have main : ∀ a b : ℤ, a ≤ b → (∀ t, a ≤ t → t ≤ b → p t ∈ S) → Joined S (p a) (p b) := by
    intro a b hab
    induction b, hab using Int.le_induction with
    | base => intro _; exact Relation.ReflTransGen.refl
    | succ n hn ih =>
      intro h
      refine (ih fun t h1 h2 => h t h1 (by omega)).tail ⟨(i, p n), ?_, Or.inl ⟨rfl, (hp n).symm⟩⟩
      rw [mem_faces]
      exact ⟨h n hn (by omega), by simp only [ftgt, ← hp]; exact h (n+1) (by omega) le_rfl⟩
  rcases le_total a b with hab | hab
  · exact main a b hab fun t h1 h2 => h t (by omega) (by omega)
  · exact (main b a hab fun t h1 h2 => h t (by omega) (by omega)).symm

theorem lineX {S : Finset C3} (y z a b : ℤ) (h : ∀ t, min a b ≤ t → t ≤ max a b → (t, y, z) ∈ S) :
    Joined S (a, y, z) (b, y, z) := line 0 (fun t => (t, y, z)) (fun _ => rfl) a b h
theorem lineY {S : Finset C3} (x z a b : ℤ) (h : ∀ t, min a b ≤ t → t ≤ max a b → (x, t, z) ∈ S) :
    Joined S (x, a, z) (x, b, z) := line 1 (fun t => (x, t, z)) (fun _ => rfl) a b h
theorem lineZ {S : Finset C3} (x y a b : ℤ) (h : ∀ t, min a b ≤ t → t ≤ max a b → (x, y, t) ∈ S) :
    Joined S (x, y, a) (x, y, b) := line 2 (fun t => (x, y, t)) (fun _ => rfl) a b h

theorem conn_of_joined {S : Finset C3} (r : C3) (hr : r ∈ S) (h : ∀ c ∈ S, Joined S c r) :
    Conn S (faces S) fsrc ftgt :=
  ⟨⟨r, hr⟩, fun _ he => (mem_faces.1 he).1, fun _ he => (mem_faces.1 he).2,
    fun u hu v hv => (h u hu).trans (h v hv).symm⟩

/-- the box of cells `[l,u)³` -/
def cube (l u : ℤ) : Finset C3 := Ico l u ×ˢ Ico l u ×ˢ Ico l u

/-- The grid graph of a cube of cells (all cells, or the inner cells `[1,N-1)³`) is connected. -/
theorem conn_cube (l u : ℤ) (h : l < u) : Conn (cube l u) (faces (cube l u)) fsrc ftgt := by
  refine conn_of_joined (l, l, l) (by simp [cube, h]) ?_
  rintro ⟨x, y, z⟩ hc
  simp only [cube, mem_product, mem_Ico] at hc
  refine ((lineX y z x l ?_).trans (lineY l z y l ?_)).trans (lineZ l l z l ?_) <;>
  · intro t _ _
    simp only [cube, mem_product, mem_Ico]
    omega

/-- cells of the virtual grid (`N = 1/ξ` cells per side) outside the core `Q_c = [2,N-2)³`: the core has side
`(1-4ξ)d`, so two layers surround it -/
def around (N : ℤ) : Finset C3 := cube 0 N \ cube 2 (N - 2)
/-- a coordinate next to the core range, on either side -/
def beside (N x : ℤ) : Prop := x = 1 ∨ x = N - 2
def deep (N x : ℤ) : Prop := 2 ≤ x ∧ x < N - 2
instance (N x : ℤ) : Decidable (beside N x) := by unfold beside; infer_instance
instance (N x : ℤ) : Decidable (deep N x) := by unfold deep; infer_instance
/-- first layer: cells sharing a face with the core -/
def first (N : ℤ) : Finset C3 := (around N).filter fun c =>
  (beside N c.1 ∧ deep N c.2.1 ∧ deep N c.2.2) ∨ (deep N c.1 ∧ beside N c.2.1 ∧ deep N c.2.2) ∨
  (deep N c.1 ∧ deep N c.2.1 ∧ beside N c.2.2)
/-- the lid: the face opposite to the contact with the core -/
def lidc (N : ℤ) (c : C3) : F3 :=
  if c.1 = 1 then (0, (0, c.2.1, c.2.2)) else if c.1 = N - 2 then (0, c) else
  if c.2.1 = 1 then (1, (c.1, 0, c.2.2)) else if c.2.1 = N - 2 then (1, c) else
  if c.2.2 = 1 then (2, (c.1, c.2.1, 0)) else (2, c)

theorem mem_around {N x y z : ℤ} : (x, y, z) ∈ around N ↔
    ((0 ≤ x ∧ x < N) ∧ (0 ≤ y ∧ y < N) ∧ (0 ≤ z ∧ z < N)) ∧ ¬ (deep N x ∧ deep N y ∧ deep N z) := by
  simp only [around, cube, mem_sdiff, mem_product, mem_Ico, deep]
theorem mem_first {N x y z : ℤ} : (x, y, z) ∈ first N ↔ (x, y, z) ∈ around N ∧
    ((beside N x ∧ deep N y ∧ deep N z) ∨ (deep N x ∧ beside N y ∧ deep N z) ∨
      (deep N x ∧ deep N y ∧ beside N z)) := by simp [first]

theorem mem_second {N x y z : ℤ} : (x, y, z) ∈ around N \ first N ↔
    ((0 ≤ x ∧ x < N) ∧ (0 ≤ y ∧ y < N) ∧ (0 ≤ z ∧ z < N)) ∧ ¬ (deep N x ∧ deep N y ∧ deep N z) ∧
    ¬ ((beside N x ∧ deep N y ∧ deep N z) ∨ (deep N x ∧ beside N y ∧ deep N z) ∨
      (deep N x ∧ deep N y ∧ beside N z)) := by
  rw [mem_sdiff, mem_first, mem_around]
  generalize ((0 ≤ x ∧ x < N) ∧ (0 ≤ y ∧ y < N) ∧ (0 ≤ z ∧ z < N)) = A
  generalize (deep N x ∧ deep N y ∧ deep N z) = B
  generalize ((beside N x ∧ deep N y ∧ deep N z) ∨ _) = C
  tauto

/-- The remaining cells (outer shell, and the cells along the edges and corners of the core) form a connected
graph ("a connected graph including the outer shell", line 3429). -/
theorem conn_second (N : ℤ) (hN : 5 ≤ N) :
    Conn (around N \ first N) (faces (around N \ first N)) fsrc ftgt := by
  have mem : ∀ {x y z : ℤ}, 0 ≤ x ∧ x < N → 0 ≤ y ∧ y < N → 0 ≤ z ∧ z < N →
      (x = 0 ∨ x = N - 1 ∨ y = 0 ∨ y = N - 1 ∨ z = 0 ∨ z = N - 1) → (x, y, z) ∈ around N \ first N := by
    intro x y z h1 h2 h3 h4
    rw [mem_second]; unfold deep beside; omega
  have shellX : ∀ x y z : ℤ, x = 0 ∨ x = N - 1 → 0 ≤ y ∧ y < N → 0 ≤ z ∧ z < N →
      Joined (around N \ first N) (x, y, z) (0, 0, 0) := fun x y z hx hy hz =>
    ((lineY x z y 0 fun t _ _ => mem (by omega) (by omega) (by omega) (by omega)).trans
      (lineZ x 0 z 0 fun t _ _ => mem (by omega) (by omega) (by omega) (by omega))).trans
      (lineX 0 0 x 0 fun t _ _ => mem (by omega) (by omega) (by omega) (by omega))
  have shellY : ∀ x y z : ℤ, y = 0 ∨ y = N - 1 → 0 ≤ x ∧ x < N → 0 ≤ z ∧ z < N →
      Joined (around N \ first N) (x, y, z) (0, 0, 0) := fun x y z hy hx hz =>
    (lineX y z x 0 fun t _ _ => mem (by omega) (by omega) (by omega) (by omega)).trans
      (shellX 0 y z (Or.inl rfl) (by omega) hz)
  have shellZ : ∀ x y z : ℤ, z = 0 ∨ z = N - 1 → 0 ≤ x ∧ x < N → 0 ≤ y ∧ y < N →
      Joined (around N \ first N) (x, y, z) (0, 0, 0) := fun x y z hz hx hy =>
    (lineX y z x 0 fun t _ _ => mem (by omega) (by omega) (by omega) (by omega)).trans
      (shellX 0 y z (Or.inl rfl) hy (by omega))
  refine conn_of_joined (0, 0, 0) (mem (by omega) (by omega) (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ hc
  have hc' := mem_second.1 hc
  obtain ⟨⟨hx, hy, hz⟩, h1, h2⟩ := hc'
  by_cases ex : x = 0 ∨ x = N - 1
  · exact shellX x y z ex hy hz
  by_cases ey : y = 0 ∨ y = N - 1
  · exact shellY x y z ey hx hz
  by_cases ez : z = 0 ∨ z = N - 1
  · exact shellZ x y z ez hx hy
  by_cases bx : beside N x
  · -- one step in direction x reaches the outer shell
    rcases bx with rfl | rfl
    · refine (lineX y z 1 0 fun t h3 h4 => ?_).trans (shellX 0 y z (Or.inl rfl) hy hz)
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact mem (by omega) hy hz (by omega)
      · exact hc
    · refine (lineX y z (N - 2) (N - 1) fun t h3 h4 => ?_).trans (shellX (N-1) y z (Or.inr rfl) hy hz)
      rcases (by omega : t = N - 1 ∨ t = N - 2) with rfl | rfl
      · exact mem (by omega) hy hz (by omega)
      · exact hc
  · have by' : beside N y := by unfold beside deep at *; omega
    rcases by' with rfl | rfl
    · refine (lineY x z 1 0 fun t h3 h4 => ?_).trans (shellY x 0 z (Or.inl rfl) hx hz)
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact mem hx (by omega) hz (by omega)
      · exact hc
    · refine (lineY x z (N - 2) (N - 1) fun t h3 h4 => ?_).trans (shellY x (N-1) z (Or.inr rfl) hx hz)
      rcases (by omega : t = N - 1 ∨ t = N - 2) with rfl | rfl
      · exact mem hx (by omega) hz (by omega)
      · exact hc

/-- The cells around the core of D.17'' are layered in the sense of `Layered`. -/
theorem layered_around (N : ℤ) (hN : 5 ≤ N) :
    Layered (around N) (first N) (faces (around N)) fsrc ftgt (lidc N) := by
  have hlid : ∀ c ∈ first N, lidc N c ∈ faces (around N) ∧
      ((fsrc (lidc N c) = c ∧ ftgt (lidc N c) ∉ first N) ∨ (ftgt (lidc N c) = c ∧ fsrc (lidc N c) ∉ first N)) := by
    rintro ⟨x, y, z⟩ hc
    rw [mem_faces]
    have h1 := (mem_first.1 hc).1
    have h2 := (mem_first.1 hc).2
    unfold lidc
    simp only
    split_ifs with a1 a2 a3 a4 a5 <;>
    simp only [fsrc, ftgt, up, mem_first, mem_around, Prod.mk.injEq, true_and, and_true] at h1 h2 ⊢ <;>
    unfold deep beside at * <;> omega
  refine ⟨fun e he => (mem_faces.1 he).1, fun e he => (mem_faces.1 he).2, filter_subset _ _,
    fun c hc => (hlid c hc).1, fun c hc => (hlid c hc).2, ?_⟩
  have : ({e ∈ faces (around N) | fsrc e ∉ first N ∧ ftgt e ∉ first N} : Finset F3) =
      faces (around N \ first N) := by
    ext e; simp only [mem_filter, mem_faces, mem_sdiff]; tauto
  rw [this]; exact conn_second N hN

set_option maxHeartbeats 4000000 in
/-- Each first-layer cell has exactly one neighbour in the core ("one raw contact"); no other cell around the core
has one. So core data enter the balance only through first-layer cells, one face each. -/
theorem core_contact (N : ℤ) (c : C3) (hc : c ∈ around N) :
    #{e ∈ faces (cube 0 N) | (fsrc e = c ∧ ftgt e ∈ cube 2 (N-2)) ∨ (ftgt e = c ∧ fsrc e ∈ cube 2 (N-2))} =
      if c ∈ first N then 1 else 0 := by
  obtain ⟨x, y, z⟩ := c
  have mc : ∀ a b c : ℤ, (a, b, c) ∈ cube 2 (N-2) ↔ deep N a ∧ deep N b ∧ deep N c := by
    intro a b c; simp only [cube, mem_product, mem_Ico, deep]
  have m0 : ∀ a b c : ℤ, (a, b, c) ∈ cube 0 N ↔ (0 ≤ a ∧ a < N) ∧ (0 ≤ b ∧ b < N) ∧ (0 ≤ c ∧ c < N) := by
    intro a b c; simp only [cube, mem_product, mem_Ico]
  have h0 := mem_around.1 hc
  split
  · next hf =>
    have h2 := (mem_first.1 hf).2
    rw [card_eq_one]
    let e0 : F3 := if x = 1 then (0, (1, y, z)) else if x = N - 2 then (0, (N-3, y, z)) else
      if y = 1 then (1, (x, 1, z)) else if y = N - 2 then (1, (x, N-3, z)) else
      if z = 1 then (2, (x, y, 1)) else (2, (x, y, N-3))
    refine ⟨e0, ?_⟩
    ext ⟨i, a, b, c⟩
    simp only [mem_filter, mem_faces, mem_singleton, e0]
    fin_cases i <;> split_ifs <;>
    simp only [fsrc, ftgt, up, mc, m0, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, true_and, and_true, false_and, iff_false] <;>
    unfold deep beside at * <;> omega
  · next hf =>
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, a, b, c⟩ _
    rw [mem_first] at hf
    have hf' : ¬ ((beside N x ∧ deep N y ∧ deep N z) ∨ (deep N x ∧ beside N y ∧ deep N z) ∨
      (deep N x ∧ deep N y ∧ beside N z)) := fun h => hf ⟨hc, h⟩
    clear hf
    fin_cases i <;> simp only [fsrc, ftgt, up, mc, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_and, and_true] <;>
    unfold deep beside at * <;> omega

/-- **D.17'' on the actual grid.** `rc c`, `ro c` are the outward fluxes of the cell `c` through its core contact and
through the faces of the box, `pc`, `po` the parities. The hypotheses are: the core record has net count zero and even
parity, the data of the box have total zero and even parity. -/
theorem D_17pp_grid (N : ℤ) (hN : 5 ≤ N) (rc ro : C3 → ℤ) (pc po : C3 → ZMod 2)
    (h1 : ∑ c ∈ around N, rc c = 0) (h2 : ∑ c ∈ around N, ro c = 0)
    (h3 : ∑ c ∈ around N, pc c = 0) (h4 : ∑ c ∈ around N, po c = 0)
    (τ : F3 → ℤ) (τp : F3 → ZMod 2) (a : F3 → ℝ) :
    ∃ (f : F3 → ℤ) (b : F3 → ZMod 2),
      (∀ c ∈ around N, dv (faces (around N)) fsrc ftgt f c + rc c + ro c = 0) ∧
      (∀ c ∈ around N, dv (faces (around N)) fsrc ftgt b c + pc c + po c = 0) ∧
      (∀ e, Tang (first N) (faces (around N)) fsrc ftgt (lidc N) e → f e = τ e ∧ b e = τp e) ∧
      ∀ e ∈ faces (around N), fsrc e ∉ first N → ftgt e ∉ first N → |(f e : ℝ) - a e| ≤
        1 + ∑ v ∈ around N \ first N, |((-(rc v + ro v) : ℤ) : ℝ) - dv (faces (around N)) fsrc ftgt
          (fun e => if fsrc e ∉ first N ∧ ftgt e ∉ first N then a e else (f e : ℝ)) v| := by
  obtain ⟨f, b, k1, k2, k3, k4⟩ := D_17pp_balance (layered_around N hN) (fun c => -(rc c + ro c))
    (by rw [sum_neg_distrib, sum_add_distrib, h1, h2]; simp) (fun c => -(pc c + po c))
    (by rw [sum_neg_distrib, sum_add_distrib, h3, h4]; simp) τ τp a
  exact ⟨f, b, fun c hc => by rw [k1 c hc]; ring, fun c hc => by rw [k2 c hc]; ring, k3, k4⟩

/-- **D.17 on the actual grid**: `N ≥ 3` cells per side, first layer = cells touching the boundary, inner cells
`[1,N-1)³` cut by moved planes (same combinatorial grid). -/
theorem D_17_grid (N : ℤ) (hN : 3 ≤ N) :
    Conn (cube 0 N) (faces (cube 0 N)) fsrc ftgt ∧ cube 0 N \ cube 1 (N-1) ⊆ cube 0 N ∧
    Conn (cube 1 (N-1)) (faces (cube 1 (N-1))) fsrc ftgt :=
  ⟨conn_cube _ _ (by omega), sdiff_subset, conn_cube _ _ (by omega)⟩

/-- The zero-sum hypothesis cannot be dropped: if the cells can all be balanced, the given data have total zero. -/
theorem balance_necessary {S : Finset V} {T : Finset E} {src tgt : E → V} (hs : ∀ e ∈ T, src e ∈ S)
    (ht : ∀ e ∈ T, tgt e ∈ S) (d : V → ℤ) (g : E → ℤ) (h : ∀ v ∈ S, dv T src tgt g v + d v = 0) :
    ∑ v ∈ S, d v = 0 := by
  have := sum_dv hs ht g
  rw [sum_congr rfl fun v hv => eq_neg_of_add_eq_zero_left (h v hv), sum_neg_distrib] at this
  omega

#print axioms D_17pp_balance
#print axioms D_17pp_grid
#print axioms D_17_balance
#print axioms D_17_grid
#print axioms core_contact
end FH.Fin
