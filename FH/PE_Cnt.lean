/-
FH.PE_Cnt: **(2) the factor `1/n!`**: every finite set of cells is the union of its connected components, and of no other family of connected, pairwise disjoint and nonadjacent sets; the family has `n!` orders. So the sum over ordered families with `1/n!` is the sum over their unions (`fam_count`). No axioms, no `sorry`.
-/
import FH.A_Hist
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
open FH.A.Hist (CConn)
open Classical in
section
variable {C : Type} [Fintype C] {adj : C → C → Prop} (hs : ∀ a b, adj a b → adj b a)
abbrev Rl (adj : C → C → Prop) (Z : Finset C) : C → C → Prop := Relation.ReflTransGen fun a b => a ∈ Z ∧ b ∈ Z ∧ adj a b
abbrev CC (adj : C → C → Prop) := {Z : Finset C // CConn adj Z}
def Apa (adj : C → C → Prop) (Z Z' : Finset C) : Prop := ∀ c ∈ Z, ∀ c' ∈ Z', c ≠ c' ∧ ¬ adj c c'
def cp (adj : C → C → Prop) (Z : Finset C) (x : C) : Finset C := Z.filter fun y => Rl adj Z x y
def cps (adj : C → C → Prop) (Z : Finset C) : Finset (CC adj) := Finset.univ.filter fun c => ∃ x ∈ Z, c.1 = cp adj Z x
include hs in
lemma Rl.sy {Z : Finset C} {x y : C} (h : Rl adj Z x y) : Rl adj Z y x := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .head ⟨s.2.1, s.1, hs _ _ s.2.2⟩ ih
include hs in
lemma cp_conn {Z : Finset C} {x : C} (hx : x ∈ Z) : CConn adj (cp adj Z x) := by
  have a : ∀ y, Rl adj Z x y → Rl adj (cp adj Z x) x y := fun y h => by
    induction h with
    | refl => exact .refl
    | @tail b c h s ih => exact ih.tail ⟨Finset.mem_filter.2 ⟨s.1, h⟩, Finset.mem_filter.2 ⟨s.2.1, h.tail s⟩, s.2.2⟩
  exact ⟨⟨x, Finset.mem_filter.2 ⟨hx, .refl⟩⟩, fun y hy z hz => (Rl.sy hs (a y (Finset.mem_filter.1 hy).2)).trans (a z (Finset.mem_filter.1 hz).2)⟩
include hs in
lemma cp_eq {Z : Finset C} {x y : C} (h : Rl adj Z x y) : cp adj Z x = cp adj Z y := by
  ext z; unfold cp; rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun q => (Rl.sy hs h).trans q, fun q => h.trans q⟩
include hs in
/-- **existence and uniqueness of the decomposition** -/
theorem fam_iff {n : ℕ} (Z : Fin n → CC adj) (Z₀ : Finset C) :
    ((Pairwise fun i j => Apa adj (Z i).1 (Z j).1) ∧ Finset.univ.biUnion (fun i => (Z i).1) = Z₀) ↔ Function.Injective Z ∧ Finset.univ.image Z = cps adj Z₀ := by
  constructor
  · rintro ⟨pw, rfl⟩
    have key : ∀ i, ∀ x ∈ (Z i).1, (Z i).1 = cp adj (Finset.univ.biUnion fun i => (Z i).1) x := fun i x hx => by
      ext y; unfold cp; rw [Finset.mem_filter]
      constructor
      · intro hy
        refine ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hy⟩, ((Z i).2.2 x hx y hy).mono fun a b h => ?_⟩
        exact ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h.1⟩, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h.2.1⟩, h.2.2⟩
      · rintro ⟨-, h⟩
        induction h with
        | refl => exact hx
        | tail _ s ih =>
          obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 s.2.1
          by_cases e : i = j
          · rw [e]; exact hj
          · exact absurd s.2.2 (pw e _ ih _ hj).2
    refine ⟨fun i j e => ?_, ?_⟩
    · by_contra n; obtain ⟨x, hx⟩ := (Z i).2.1
      exact (pw n x hx x (e ▸ hx)).1 rfl
    · ext c; unfold cps; rw [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, -, rfl⟩; obtain ⟨x, hx⟩ := (Z i).2.1
        exact ⟨Finset.mem_univ _, x, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩, key i x hx⟩
      · rintro ⟨-, x, hx, e⟩; obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
        exact ⟨i, Finset.mem_univ i, Subtype.ext ((key i x hi).trans e.symm)⟩
  · rintro ⟨inj, im⟩
    have sub : ∀ i, ∃ x ∈ Z₀, (Z i).1 = cp adj Z₀ x := fun i => by
      have : Z i ∈ cps adj Z₀ := by rw [← im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (Finset.mem_filter.1 this).2
    refine ⟨fun i j n c hc c' hc' => ?_, ?_⟩
    · obtain ⟨x, hx, ex⟩ := sub i; obtain ⟨y, hy, ey⟩ := sub j
      rw [ex] at hc; rw [ey] at hc'
      have hc := Finset.mem_filter.1 hc; have hc' := Finset.mem_filter.1 hc'
      have bad : ¬ Rl adj Z₀ c c' := fun r => n (inj (Subtype.ext (by rw [ex, ey]; exact cp_eq hs ((hc.2.trans r).trans (Rl.sy hs hc'.2)))))
      exact ⟨fun e => bad (e ▸ .refl), fun a => bad (.single ⟨hc.1, hc'.1, a⟩)⟩
    · ext x; rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨i, -, h⟩; obtain ⟨y, _, e⟩ := sub i; rw [e] at h; exact (Finset.mem_filter.1 h).1
      · intro hx
        have : (⟨cp adj Z₀ x, cp_conn hs hx⟩ : CC adj) ∈ cps adj Z₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
        rw [← im] at this; obtain ⟨i, -, e⟩ := Finset.mem_image.1 this
        exact ⟨i, Finset.mem_univ i, by rw [e]; exact Finset.mem_filter.2 ⟨hx, .refl⟩⟩
/-- number of orders -/
lemma cnt {A : Type} [Fintype A] (n : ℕ) (T : Finset A) : (Finset.univ.filter fun Z : Fin n → A => Function.Injective Z ∧ Finset.univ.image Z = T).card = if T.card = n then n.factorial else 0 := by
  split_ifs with h
  · have e : {Z : Fin n → A // Function.Injective Z ∧ Finset.univ.image Z = T} ≃ (Fin n ≃ T) :=
      { toFun := fun Z => Equiv.ofBijective (fun i => ⟨Z.1 i, (Finset.ext_iff.1 Z.2.2 _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
          ⟨fun i j e => Z.2.1 (congrArg Subtype.val e), fun ⟨a, ha⟩ => by
            obtain ⟨i, -, e⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 Z.2.2 a).2 ha); exact ⟨i, Subtype.ext e⟩⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i j e => f.injective (Subtype.ext e), by
          ext a; rw [Finset.mem_image]; exact ⟨fun ⟨i, _, e⟩ => e ▸ (f i).2, fun ha => ⟨f.symm ⟨a, ha⟩, Finset.mem_univ _, by rw [f.apply_symm_apply]⟩⟩⟩
        left_inv := fun Z => rfl
        right_inv := fun f => Equiv.ext fun i => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_equiv ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h])).symm), Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro Z - ⟨h1, h2⟩; apply h; rw [← h2, Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
include hs in
/-- **`1/n!`** -/
theorem fam_count (t : Finset C → ℂ) : ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' Z : Fin n → CC adj, (if Pairwise fun i j => Apa adj (Z i).1 (Z j).1 then t (Finset.univ.biUnion fun i => (Z i).1) else 0) = ∑ Z₀ : Finset C, t Z₀ := by
  have e : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' Z : Fin n → CC adj, (if Pairwise fun i j => Apa adj (Z i).1 (Z j).1 then t (Finset.univ.biUnion fun i => (Z i).1) else 0) = ∑ Z₀ : Finset C, if (cps adj Z₀).card = n then t Z₀ else 0 := fun n => by
    rw [tsum_fintype]
    have a : ∀ Z : Fin n → CC adj, (if Pairwise fun i j => Apa adj (Z i).1 (Z j).1 then t (Finset.univ.biUnion fun i => (Z i).1) else 0) = ∑ Z₀ : Finset C, if Function.Injective Z ∧ Finset.univ.image Z = cps adj Z₀ then t Z₀ else 0 := fun Z => by
      simp only [← fam_iff hs]
      by_cases p : Pairwise fun i j => Apa adj (Z i).1 (Z j).1
      · rw [if_pos p]; simp only [p, true_and]; rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      · rw [if_neg p]; symm; exact Finset.sum_eq_zero fun Z₀ _ => if_neg fun h => p h.1
    simp only [a]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z₀ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have k : ∀ m : ℕ, m = (if (cps adj Z₀).card = n then n.factorial else 0) → ((n.factorial : ℂ)⁻¹) * ((m : ℂ) * t Z₀) = if (cps adj Z₀).card = n then t Z₀ else 0 := ?_
    · refine k _ ?_; convert cnt n (cps adj Z₀)
    rintro m rfl
    split_ifs with h
    · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_mul]
    · simp
  simp only [e]
  let K := (Finset.univ.sup fun Z₀ : Finset C => (cps adj Z₀).card) + 1
  rw [tsum_eq_sum (s := Finset.range K) fun n hn => ?_, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun Z₀ _ => ?_
    rw [Finset.sum_ite_eq, if_pos]
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun Z₀ : Finset C => (cps adj Z₀).card) (Finset.mem_univ Z₀)))
  · refine Finset.sum_eq_zero fun Z₀ _ => if_neg fun h => hn ?_
    rw [← h]; exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun Z₀ : Finset C => (cps adj Z₀).card) (Finset.mem_univ Z₀)))
end
end FH.PE
#print axioms FH.PE.fam_iff
#print axioms FH.PE.fam_count
