/-
  Operation B has two kinds of crossings. A raw crossing can have an
  arbitrarily short prescribed window, whereas standard crossings must
  stay at polynomial distance even from those raw crossings. Insert the
  windows in increasing order of required subinterval size.
-/
import FH.Q_OpA
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.B
open FH Finset
variable {K : Type} [Fintype K]

theorem slots_var (lo len δ : K → ℝ) (hδ : ∀ i, 0 < δ i) (hL : ∀ i, 0 < len i)
    (A : Finset ℝ) (h : ∀ i, 4 * δ i * ((A.card : ℝ) + Fintype.card K + 2) ≤ len i) :
    ∃ c : K → ℝ, (∀ i, lo i ≤ c i ∧ c i + δ i ≤ lo i + len i) ∧
      (∀ i, ∀ t ∈ A, 2 * δ i ≤ |c i - t|) ∧
      ∀ i j, i ≠ j → 2 * max (δ i) (δ j) ≤ |c i - c j| := by
  classical
  have aux : ∀ S : Finset K, ∃ c : K → ℝ,
      (∀ i ∈ S, lo i ≤ c i ∧ c i + δ i ≤ lo i + len i) ∧
      (∀ i ∈ S, ∀ t ∈ A, 2 * δ i ≤ |c i - t|) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * max (δ i) (δ j) ≤ |c i - c j| := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with hS | hS
      · subst S; exact ⟨fun _ => 0, by simp, by simp, by simp⟩
      obtain ⟨a, ha, hm⟩ := S.exists_max_image δ hS
      obtain ⟨c, h1, h2, h3⟩ := ih _ (erase_ssubset ha)
      let F := A ∪ (S.erase a).image c
      have hF : (F.card : ℝ) ≤ A.card + Fintype.card K := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left
          (card_image_le.trans (card_le_univ (S.erase a))) A.card)
      have hN : 4 * δ a * ((F.card : ℝ) + Fintype.card Unit + 1) ≤ len a := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by have := hδ a; positivity)) (h a)
        rw [Fintype.card_unit]; push_cast; linarith
      obtain ⟨y, hy, hyA, -⟩ := slots (fun _ : Unit => lo a) (hL a) F (hδ a) hN
      refine ⟨Function.update c a (y ()), fun i hi => ?_, fun i hi t ht => ?_, fun i hi j hj hij => ?_⟩
      · by_cases he : i = a
        · subst i; rw [Function.update_self]; exact hy ()
        · rw [Function.update_of_ne he]; exact h1 _ (mem_erase.2 ⟨he, hi⟩)
      · by_cases he : i = a
        · subst i; rw [Function.update_self]; exact hyA () t (mem_union_left _ ht)
        · rw [Function.update_of_ne he]; exact h2 _ (mem_erase.2 ⟨he, hi⟩) t ht
      · by_cases he : i = a
        · subst i
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij), max_eq_left (hm _ hj)]
          exact hyA () _ (mem_union_right _ (mem_image_of_mem c (mem_erase.2 ⟨Ne.symm hij, hj⟩)))
        · rw [Function.update_of_ne he]
          by_cases he' : j = a
          · subst j
            rw [Function.update_self, max_eq_right (hm _ hi), abs_sub_comm]
            exact hyA () _ (mem_union_right _ (mem_image_of_mem c (mem_erase.2 ⟨he, hi⟩)))
          · rw [Function.update_of_ne he']
            exact h3 _ (mem_erase.2 ⟨he, hi⟩) _ (mem_erase.2 ⟨he', hj⟩) hij
  obtain ⟨c, h1, h2, h3⟩ := aux univ
  exact ⟨c, fun i => h1 i (mem_univ _), fun i => h2 i (mem_univ _), fun i j => h3 i (mem_univ _) j (mem_univ _)⟩

/-- Requirements on a family of chosen times, indexed by the crossings. -/
structure Pick (lo len δ : K → ℝ) (A : Finset ℝ) (t : K → ℝ) : Prop where
  slot : ∀ i, lo i ≤ t i ∧ t i ≤ lo i + len i
  avoid : ∀ i, ∀ a ∈ A, δ i ≤ |t i - a|
  sep : ∀ i j, i ≠ j → δ i ≤ |t i - t j|

theorem ordered_slots (lo len δ : K → ℝ) (hδ : ∀ i, 0 < δ i) (hL : ∀ i, 0 < len i)
    (A : Finset ℝ) (h : ∀ i, 4 * δ i * ((A.card : ℝ) + Fintype.card K + 2) ≤ len i) :
    ∃ (e : Fin (Fintype.card K) ≃ K) (Sl : Set (Fin (Fintype.card K) → ℝ)),
      MeasurableSet Sl ∧ (volume Sl = ∏ i, ENNReal.ofReal (δ i)) ∧
      ∀ t ∈ Sl, StrictMono t ∧ Pick lo len δ A (fun i => t (e.symm i)) := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := slots_var lo len δ hδ hL A h
  obtain ⟨e, he⟩ := ord c (by
    intro i j hne hij
    have hh := h3 i j hne
    rw [hij, sub_self, abs_zero] at hh
    linarith [hδ i, le_max_left (δ i) (δ j)])
  let Sl := Set.univ.pi fun i => Set.Icc (c (e i)) (c (e i) + δ (e i))
  refine ⟨e, Sl, MeasurableSet.univ_pi fun _ => measurableSet_Icc, ?_, ?_⟩
  · unfold Sl
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, add_sub_cancel_left]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  intro t ht
  have rt (i : Fin (Fintype.card K)) : c (e i) ≤ t i ∧ t i ≤ c (e i) + δ (e i) := ht i (Set.mem_univ _)
  have ks (i : K) : c i ≤ t (e.symm i) ∧ t (e.symm i) ≤ c i + δ i := by
    simpa using rt (e.symm i)
  refine ⟨fun i j hij => ?_, fun i => ⟨(h1 i).1.trans (ks i).1, (ks i).2.trans (h1 i).2⟩,
    fun i y hy => ?_, fun i j hij => ?_⟩
  · have hc : c (e i) < c (e j) := he hij
    have hh := h3 _ _ (fun h => hij.ne (e.injective h))
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hc)] at hh
    linarith [(rt i).2, (rt j).1, hδ (e i), le_max_left (δ (e i)) (δ (e j))]
  · rcases le_abs.1 (h2 i y hy) with h | h
    · exact le_trans (by linarith [(ks i).1, hδ i]) (le_abs_self _)
    · exact le_trans (by linarith [(ks i).2]) (neg_le_abs _)
  · have hm := le_max_left (δ i) (δ j)
    have hn := le_max_right (δ i) (δ j)
    rcases le_abs.1 (h3 i j hij) with h | h
    · exact le_trans (by linarith [(ks i).1, (ks j).2]) (le_abs_self _)
    · exact le_trans (by linarith [(ks i).2, (ks j).1]) (neg_le_abs _)

#print axioms ordered_slots
end FH.QG.SH.B
