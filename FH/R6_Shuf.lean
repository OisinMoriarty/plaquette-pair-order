/-
FH.R6_Shuf: **"the base measure on finite event sets over a disjoint union of label spaces is the product of the base measures"** (proof of Lemma C.1), for a class `A` of labelled times that depends on the label AND the time ("all its sites lie in B_Q and its time lies in the interval").
From `FH.HX.Sh.shuffle` with labels `E × Bool`. No axioms, no `sorry`.
-/
import FH.HX_WN
import FH.R6_Can
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.HX.Sh
variable {E : Type} [Countable E]
open Classical in
theorem shuffleA (Ψ : Multiset (ℝ × E) → ℝ≥0∞) (hΨ : ∀ (n : ℕ) (ev : Fin n → E), Measurable fun ts : Fin n → ℝ => Ψ (ms ts ev)) (a b : ℝ) (A : ℝ × E → Prop) (hA : ∀ e, MeasurableSet {t | A (t, e)}) :
    ∑' n : ℕ, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) =
    ∑' k : ℕ, ∑' e1 : Fin k → E, ∫⁻ s in Sx a b k, if ∀ i, A (s i, e1 i) then ∑' l : ℕ, ∑' e2 : Fin l → E, ∫⁻ t in Sx a b l, (if ∀ i, ¬ A (t i, e2 i) then Ψ (ms s e1 + ms t e2) else 0) else 0 := by
  let pr : ℝ × E × Bool → ℝ × E := fun p => (p.1, p.2.1)
  let Ψ' : Multiset (ℝ × E × Bool) → ℝ≥0∞ := fun m => if ∀ p ∈ m, (p.2.2 = true ↔ A (pr p)) then Ψ (m.map pr) else 0
  have mp : ∀ {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E × Bool), (ms ts ev).map pr = ms ts fun i => (ev i).1 := fun ts ev => by unfold ms; rw [Multiset.map_map]; rfl
  have mem : ∀ {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E × Bool), (∀ p ∈ ms ts ev, (p.2.2 = true ↔ A (pr p))) ↔ ∀ i, ((ev i).2 = true ↔ A (ts i, (ev i).1)) := fun ts ev => by
    unfold ms; simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h i => h i (Finset.mem_univ_val i), fun h i _ => h i⟩
  have mA : ∀ {n : ℕ} (i : Fin n) (e : E), MeasurableSet {ts : Fin n → ℝ | A (ts i, e)} := fun {n} i e => by
    have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
    exact mi (hA e)
  have val : ∀ {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E × Bool), Ψ' (ms ts ev) = if ∀ i, ((ev i).2 = true ↔ A (ts i, (ev i).1)) then Ψ (ms ts fun i => (ev i).1) else 0 := fun ts ev => by
    show (if _ then _ else _) = _; rw [mp]; simp only [mem]
  have hΨ' : ∀ (n : ℕ) (ev : Fin n → E × Bool), Measurable fun ts : Fin n → ℝ => Ψ' (ms ts ev) := fun n ev => by
    simp only [val]
    exact Measurable.ite (mall fun i => miff (MeasurableSet.const _) (mA i _)) (hΨ n _) measurable_const
  have S := shuffle Ψ' hΨ' a b fun e : E × Bool => e.2 = true
  -- left side
  have L : ∀ n, ∑' ev : Fin n → E × Bool, ∫⁻ ts in Sx a b n, Ψ' (ms ts ev) = ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) := fun n => by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) fun _ => Bool).symm.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun ev => ?_
    rw [tsum_fintype]
    have e : ∀ β : Fin n → Bool, ∫⁻ ts in Sx a b n, Ψ' (ms ts ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) fun _ => Bool).symm (ev, β))) = ∫⁻ ts in Sx a b n, (if ∀ i, (β i = true ↔ A (ts i, ev i)) then Ψ (ms ts ev) else 0) :=
      fun β => lintegral_congr fun ts => by
        rw [val]
        by_cases h : ∀ i, (β i = true ↔ A (ts i, ev i))
        · rw [if_pos h]; exact if_pos h
        · rw [if_neg h]; exact if_neg h
    rw [Finset.sum_congr rfl fun β _ => e β]
    have q := lintegral_finset_sum (μ := volume.restrict (Sx a b n)) (Finset.univ : Finset (Fin n → Bool)) (f := fun β ts => if ∀ i, (β i = true ↔ A (ts i, ev i)) then Ψ (ms ts ev) else 0)
      fun β _ => Measurable.ite (mall fun i => miff (MeasurableSet.const _) (mA i _)) (hΨ n _) measurable_const
    rw [← q]
    refine lintegral_congr fun ts => ?_
    show ∑ β : Fin n → Bool, (if ∀ i, (β i = true ↔ A (ts i, ev i)) then Ψ (ms ts ev) else 0) = _
    rw [Finset.sum_eq_single (fun i => decide (A (ts i, ev i))) (fun β _ hβ => if_neg fun h => hβ (funext fun i => by
      have := h i; by_cases q : A (ts i, ev i) <;> simp [q] at this ⊢ <;> exact this)) fun h => absurd (Finset.mem_univ _) h]
    exact if_pos fun i => decide_eq_true_iff
  rw [tsum_congr L] at S
  rw [S]
  -- right side
  let c1 : E ≃ {e : E × Bool // e.2 = true} := ⟨fun e => ⟨(e, true), rfl⟩, fun e => e.1.1, fun e => rfl, fun ⟨⟨e, b⟩, h⟩ => by dsimp only at h; subst h; rfl⟩
  let c2 : E ≃ {e : E × Bool // ¬ e.2 = true} := ⟨fun e => ⟨(e, false), by simp⟩, fun e => e.1.1, fun e => rfl, fun ⟨⟨e, b⟩, h⟩ => by
    have : b = false := by simpa using h
    subst this; rfl⟩
  refine tsum_congr fun k => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin k)) c1).tsum_eq]
  refine tsum_congr fun e1 => lintegral_congr fun s => ?_
  have R : ∀ (l : ℕ) (e2 : Fin l → E) (t : Fin l → ℝ), Ψ' (ms s (fun i => ((Equiv.arrowCongr (Equiv.refl (Fin k)) c1) e1 i).1) + ms t fun i => ((Equiv.arrowCongr (Equiv.refl (Fin l)) c2) e2 i).1) =
      if (∀ i, A (s i, e1 i)) then (if ∀ i, ¬ A (t i, e2 i) then Ψ (ms s e1 + ms t e2) else 0) else 0 := fun l e2 t => by
    show (if _ then _ else _) = _
    rw [Multiset.map_add, mp, mp]
    have h : (∀ p ∈ ms s (fun i => ((Equiv.arrowCongr (Equiv.refl (Fin k)) c1) e1 i).1) + ms t fun i => ((Equiv.arrowCongr (Equiv.refl (Fin l)) c2) e2 i).1, (p.2.2 = true ↔ A (pr p))) ↔ (∀ i, A (s i, e1 i)) ∧ ∀ i, ¬ A (t i, e2 i) := by
      simp only [Multiset.mem_add, or_imp, forall_and]
      rw [mem, mem]
      refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
      · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ => rfl⟩⟩
      · exact ⟨fun h q => Bool.false_ne_true (h.2 q), fun h => ⟨fun q => absurd q Bool.false_ne_true, fun q => absurd q h⟩⟩
    by_cases h1 : ∀ i, A (s i, e1 i)
    · by_cases h2 : ∀ i, ¬ A (t i, e2 i)
      · rw [if_pos (h.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; rfl
      · rw [if_neg fun q => h2 (h.1 q).2, if_pos h1, if_neg h2]
    · rw [if_neg fun q => h1 (h.1 q).1, if_neg h1]
  by_cases h1 : ∀ i, A (s i, e1 i)
  · rw [if_pos h1]
    refine tsum_congr fun l => ?_
    rw [← (Equiv.arrowCongr (Equiv.refl (Fin l)) c2).tsum_eq]
    refine tsum_congr fun e2 => lintegral_congr fun t => ?_
    rw [R, if_pos h1]
  · rw [if_neg h1]
    refine ENNReal.tsum_eq_zero.2 fun l => ?_
    rw [← (Equiv.arrowCongr (Equiv.refl (Fin l)) c2).tsum_eq]
    refine ENNReal.tsum_eq_zero.2 fun e2 => ?_
    simp only [R, if_neg h1, lintegral_zero]
end FH.R6
#print axioms FH.R6.shuffleA
