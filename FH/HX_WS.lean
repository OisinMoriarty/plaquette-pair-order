/-
FH.HX_WS: calculus of sums/integrals over time-ordered labelled lists: shuffle with classes that depend on time and label (`shuffleT`), and factorisation over finitely many disjoint classes (`J_classes`).
Used for Lemma B.7(2). No axioms, no `sorry`.
-/
import FH.HX_WO
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Sh
open Classical in
def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0
theorem ind_t {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_ne (p : Prop) : ind p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le p)
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> by_cases h' : q <;> simp [ind, h, h']
theorem ind_meas {X : Type} [MeasurableSpace X] {p : X → Prop} (h : MeasurableSet {x | p x}) : Measurable fun x => ind (p x) := by
  unfold ind; exact Measurable.ite h measurable_const measurable_const
variable {E : Type} [Countable E]
/-- sum over labelled lists, integral over ordered times -/
def J (a b : ℝ) (G : Multiset (ℝ × E) → ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, G (ms ts ev)
/-- measurable in the times -/
def MM (G : Multiset (ℝ × E) → ℝ≥0∞) : Prop := ∀ (n : ℕ) (ev : Fin n → E), Measurable fun ts : Fin n → ℝ => G (ms ts ev)
theorem ms_forall {ι : Type} [Fintype ι] {ts : ι → ℝ} {ev : ι → E} {p : ℝ → E → Prop} : (∀ x ∈ ms ts ev, p x.1 x.2) ↔ ∀ i, p (ts i) (ev i) := by unfold ms; simp
theorem all_meas {p : ℝ → E → Prop} (hp : ∀ e, MeasurableSet {t | p t e}) {ι : Type} [Fintype ι] (ev : ι → E) : MeasurableSet {ts : ι → ℝ | ∀ i, p (ts i) (ev i)} := by
  rw [show {ts : ι → ℝ | ∀ i, p (ts i) (ev i)} = ⋂ i, (fun ts : ι → ℝ => ts i) ⁻¹' {t | p t (ev i)} by ext; simp]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (hp _)
theorem MM.indmul {G : Multiset (ℝ × E) → ℝ≥0∞} (hG : MM G) {p : ℝ → E → Prop} (hp : ∀ e, MeasurableSet {t | p t e}) : MM fun M => ind (∀ x ∈ M, p x.1 x.2) * G M := fun n ev => by
  simp only [ms_forall]; exact (ind_meas (all_meas hp ev)).mul (hG n ev)
theorem MM.joint {G : Multiset (ℝ × E) → ℝ≥0∞} (hG : MM G) {k l : ℕ} (e1 : Fin k → E) (e2 : Fin l → E) : Measurable fun z : (Fin k → ℝ) × (Fin l → ℝ) => G (ms z.1 e1 + ms z.2 e2) := by
  have := (hΨ' G hG (Sum.elim e1 e2)).comp ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin l => ℝ).symm.measurable)
  have e : (fun z : (Fin k → ℝ) × (Fin l → ℝ) => G (ms z.1 e1 + ms z.2 e2)) = fun z => G (ms (Sum.elim z.1 z.2) (Sum.elim e1 e2)) := by
    funext z; rw [ms_sum]; rfl
  rw [e]; exact this
theorem MM.addl {G : Multiset (ℝ × E) → ℝ≥0∞} (hG : MM G) {k : ℕ} (s : Fin k → ℝ) (e1 : Fin k → E) : MM fun M => G (ms s e1 + M) := fun n ev => (hG.joint e1 ev).comp measurable_prodMk_left
theorem ms_map {E' : Type} {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E') (f : E' → E) : (ms ts ev).map (fun y => (y.1, f y.2)) = ms ts (f ∘ ev) := by unfold ms; rw [Multiset.map_map]; rfl
/-- **shuffle with classes depending on time and label** -/
theorem shuffleT {G : Multiset (ℝ × E) → ℝ≥0∞} (hG : MM G) (a b : ℝ) {p : ℝ → E → Prop} (hp : ∀ e, MeasurableSet {t | p t e}) :
    J a b G = ∑' k : ℕ, ∑' e1 : Fin k → E, ∫⁻ s in Sx a b k, ind (∀ i, p (s i) (e1 i)) * J a b fun M => ind (∀ x ∈ M, ¬ p x.1 x.2) * G (ms s e1 + M) := by
  classical
  let fg : ℝ × (E × Bool) → ℝ × E := fun y => (y.1, y.2.1)
  let G' : Multiset (ℝ × (E × Bool)) → ℝ≥0∞ := fun M => ind (∀ y ∈ M, (y.2.2 = true ↔ p y.1 y.2.1)) * G (M.map fg)
  have hp' : ∀ e : E × Bool, MeasurableSet {t : ℝ | e.2 = true ↔ p t e.1} := fun e => by
    cases h : e.2
    · rw [show {t : ℝ | false = true ↔ p t e.1} = {t | p t e.1}ᶜ by ext; simp]; exact (hp e.1).compl
    · simpa using hp e.1
  have mfg : ∀ {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E × Bool), (ms ts ev).map fg = ms ts (Prod.fst ∘ ev) := fun ts ev => ms_map ts ev Prod.fst
  have hG' : ∀ (n : ℕ) (ev : Fin n → E × Bool), Measurable fun ts : Fin n → ℝ => G' (ms ts ev) := fun n ev => by
    simp only [G', mfg]
    have := (ind_meas (all_meas (p := fun t (e : E × Bool) => e.2 = true ↔ p t e.1) hp' ev)).mul (hG n (Prod.fst ∘ ev))
    simp only [← ms_forall (p := fun t (e : E × Bool) => e.2 = true ↔ p t e.1)] at this; exact this
  have key := shuffle G' hG' a b fun e : E × Bool => e.2 = true
  have L : ∀ n, ∑' ev : Fin n → E × Bool, ∫⁻ ts in Sx a b n, G' (ms ts ev) = ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, G (ms ts ev) := fun n => by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => Bool)).symm.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun ev => ?_
    have h1 : ∀ (c : Fin n → Bool) (ts : Fin n → ℝ), G' (ms ts ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => Bool)).symm (ev, c))) = ind (∀ i, (c i = true ↔ p (ts i) (ev i))) * G (ms ts ev) := fun c ts => by
      simp only [G', mfg]
      congr 1
      exact congrArg ind (propext (ms_forall (p := fun t (e : E × Bool) => e.2 = true ↔ p t e.1)))
    simp only [h1]
    rw [tsum_fintype, ← lintegral_finset_sum _ fun c _ => (ind_meas (by
      rw [show {ts : Fin n → ℝ | ∀ i, (c i = true ↔ p (ts i) (ev i))} = {ts | ∀ i, (((ev i, c i) : E × Bool).2 = true ↔ p (ts i) ((ev i, c i) : E × Bool).1)} from rfl]
      exact all_meas (p := fun t (e : E × Bool) => e.2 = true ↔ p t e.1) hp' fun i => (ev i, c i))).mul (hG n ev)]
    refine lintegral_congr fun ts => ?_
    rw [Finset.sum_eq_single fun i => decide (p (ts i) (ev i)), ind_t (fun i => by simp), one_mul]
    · intro c _ hc
      rw [ind_f, zero_mul]
      intro h; exact hc (funext fun i => by rw [Bool.eq_iff_iff]; simpa using h i)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [L] at key
  unfold J
  rw [key]
  let q1 : E ≃ {e : E × Bool // e.2 = true} := ⟨fun e => ⟨(e, true), rfl⟩, fun e => e.1.1, fun _ => rfl, fun ⟨⟨e, c⟩, h⟩ => by cases h; rfl⟩
  let q2 : E ≃ {e : E × Bool // ¬ e.2 = true} := ⟨fun e => ⟨(e, false), by simp⟩, fun e => e.1.1, fun _ => rfl, fun ⟨⟨e, c⟩, h⟩ => by cases c; exacts [rfl, absurd rfl h]⟩
  refine tsum_congr fun k => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin k)) q1).tsum_eq]
  refine tsum_congr fun e1 => lintegral_congr fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin l)) q2).tsum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun e2 => ?_
  rw [← lintegral_const_mul' _ _ (ind_ne _)]
  refine lintegral_congr fun t => ?_
  simp only [G', Multiset.map_add, mfg]
  rw [← mul_assoc, ← ind_and]
  congr 1
  refine congrArg ind (propext ?_)
  simp only [Multiset.mem_add, or_imp, forall_and]
  refine and_congr ?_ ?_
  · rw [ms_forall (p := fun t (e : E × Bool) => e.2 = true ↔ p t e.1)]
    exact forall_congr' fun i => by simp [q1]
  · rw [ms_forall (p := fun t (e : E × Bool) => e.2 = true ↔ p t e.1), ms_forall (p := fun t e => ¬ p t e)]
    exact forall_congr' fun i => by simp [q2]
theorem ne_ae' {l : ℕ} {S : Set ℝ} (hS : S.Countable) : ∀ᵐ r : Fin l → ℝ, ∀ j, r j ∉ S := by
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ c ∈ S, ∀ᵐ r : Fin l → ℝ, r j ≠ c := fun c _ => by
    have : (volume : Measure (Fin l → ℝ)) {r | r j = c} = 0 := by rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin l => (volume : Measure ℝ)) j c
    rw [ae_iff]; simpa using this
  exact ((ae_ball_iff hS).2 h).mono fun r h hj => h _ hj rfl
/-- comparison off a countable set of times -/
theorem J_le {a b : ℝ} {G G' : Multiset (ℝ × E) → ℝ≥0∞} {S : Set ℝ} (hS : S.Countable) (h : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → E), ts ∈ Sx a b n → (∀ i, ts i ∉ S) → G (ms ts ev) ≤ G' (ms ts ev)) : J a b G ≤ J a b G' :=
  ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ n)).2 ((ne_ae' hS).mono fun ts h1 h2 => h n ts ev h2 h1))
theorem J_congr {a b : ℝ} {G G' : Multiset (ℝ × E) → ℝ≥0∞} (h : ∀ M, G M = G' M) : J a b G = J a b G' := by rw [show G = G' from funext h]
theorem J_mul {a b : ℝ} {G : Multiset (ℝ × E) → ℝ≥0∞} (hG : MM G) (c : ℝ≥0∞) : J a b (fun M => c * G M) = c * J a b G := by
  unfold J; rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun ev => lintegral_const_mul _ (hG n ev)
/-- lists with all times in a smaller window -/
theorem J_window {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) {p : ℝ → E → Prop} (hp : ∀ t e, p t e → a' < t ∧ t < b') (G : Multiset (ℝ × E) → ℝ≥0∞) :
    J a b (fun M => ind (∀ x ∈ M, p x.1 x.2) * G M) ≤ J a' b' G := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_indicator (Sx_meas _ _ _), ← lintegral_indicator (Sx_meas _ _ _)]
  refine lintegral_mono fun ts => ?_
  by_cases h : ts ∈ Sx a b n ∧ ∀ i, p (ts i) (ev i)
  · rw [Set.indicator_of_mem h.1, Set.indicator_of_mem (show ts ∈ Sx a' b' n from ⟨h.1.1, fun i => hp _ _ (h.2 i)⟩)]
    exact mul_le_of_le_one_left (zero_le _) (ind_le _)
  · by_cases h1 : ts ∈ Sx a b n
    · rw [Set.indicator_of_mem h1]; beta_reduce; rw [ind_f (fun h2 => h ⟨h1, ms_forall.1 h2⟩), zero_mul]; exact zero_le _
    · rw [Set.indicator_of_notMem h1]; exact zero_le _
open Classical in
theorem MM.filt {G : Multiset (ℝ × E) → ℝ≥0∞} (hG : MM G) {p : ℝ → E → Prop} (hp : ∀ e, MeasurableSet {t | p t e}) : MM fun M => G (M.filter fun x => p x.1 x.2) := fun n ev => by
  have e : (fun ts : Fin n → ℝ => G ((ms ts ev).filter fun x => p x.1 x.2)) = fun ts => ∑ S : Finset (Fin n), ind (∀ i, (i ∈ S ↔ p (ts i) (ev i))) * G (ms (fun i : S => ts i) fun i : S => ev i) := by
    funext ts
    rw [Finset.sum_eq_single (Finset.univ.filter fun i => p (ts i) (ev i)), ind_t (fun i => by simp), one_mul]
    · congr 1
      unfold ms
      rw [Multiset.filter_map]
      have : ((Finset.univ : Finset (Fin n)).val.filter ((fun x : ℝ × E => p x.1 x.2) ∘ fun i => (ts i, ev i))) = (Finset.univ.filter fun i => p (ts i) (ev i)).val := rfl
      rw [this]
      conv_lhs => rw [← Multiset.attach_map_val (Finset.univ.filter fun i => p (ts i) (ev i)).val, Multiset.map_map]
      rfl
    · intro S _ hS
      rw [ind_f, zero_mul]
      intro h; exact hS (Finset.ext fun i => by rw [h i]; simp)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Finset.measurable_sum _ fun S _ => (ind_meas ?_).mul ?_
  · rw [show {ts : Fin n → ℝ | ∀ i, (i ∈ S ↔ p (ts i) (ev i))} = ⋂ i, (fun ts : Fin n → ℝ => ts i) ⁻¹' {t | i ∈ S ↔ p t (ev i)} by ext; simp]
    refine MeasurableSet.iInter fun i => measurable_pi_apply i ?_
    by_cases h : i ∈ S
    · simpa [h] using hp (ev i)
    · rw [show {t : ℝ | i ∈ S ↔ p t (ev i)} = {t | p t (ev i)}ᶜ by ext; simp [h]]; exact (hp (ev i)).compl
  · exact (hΨ' G hG fun i : S => ev i).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
open Classical in
/-- **factorisation over disjoint classes** -/
theorem J_classes {ι : Type} (a b : ℝ) {p : ι → ℝ → E → Prop} (hp : ∀ i e, MeasurableSet {t | p i t e}) {G : ι → Multiset (ℝ × E) → ℝ≥0∞} (hG : ∀ i, MM (G i)) (I : Finset ι) :
    (∀ i ∈ I, ∀ j ∈ I, ∀ t e, p i t e → p j t e → i = j) →
    J a b (fun M => ind (∀ x ∈ M, ∃ i ∈ I, p i x.1 x.2) * ∏ i ∈ I, G i (M.filter fun x => p i x.1 x.2)) = ∏ i ∈ I, J a b fun M => ind (∀ x ∈ M, p i x.1 x.2) * G i M := by
  have hI : ∀ (I : Finset ι) e, MeasurableSet {t | ∃ i ∈ I, p i t e} := fun I e => by
    rw [show {t | ∃ i ∈ I, p i t e} = ⋃ i ∈ I, {t | p i t e} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => hp i e
  have mm : ∀ I : Finset ι, MM fun M => ind (∀ x ∈ M, ∃ i ∈ I, p i x.1 x.2) * ∏ i ∈ I, G i (M.filter fun x => p i x.1 x.2) := fun I =>
    MM.indmul (G := fun M => ∏ i ∈ I, G i (M.filter fun x => p i x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((hG i).filt (hp i)) n ev) (p := fun t e => ∃ i ∈ I, p i t e) (hI I)
  induction I using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty, mul_one]
    unfold J
    rw [tsum_eq_single 0, tsum_eq_single (Fin.elim0 : Fin 0 → E) fun ev h => absurd (Subsingleton.elim _ _) h]
    · have : Sx a b 0 = Set.univ := by ext ts; simp [Sx, StrictMono]
      have h2 : ∀ ts : Fin 0 → ℝ, ind (∀ x ∈ ms ts (Fin.elim0 : Fin 0 → E), ∃ i ∈ (∅ : Finset ι), p i x.1 x.2) = 1 := fun ts => ind_t (by simp [ms])
      simp only [h2]
      rw [this, Measure.restrict_univ, lintegral_const, volume_pi, Measure.pi_of_empty]; simp
    · intro n hn
      refine ENNReal.tsum_eq_zero.2 fun ev => ?_
      have h2 : ∀ ts : Fin n → ℝ, ind (∀ x ∈ ms ts ev, ∃ i ∈ (∅ : Finset ι), p i x.1 x.2) = 0 := fun ts => ind_f fun h => by
        have := h _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)))
        simp at this
      simp only [h2, lintegral_zero]
  | insert j I hj ih =>
    intro dis
    have ih := ih fun i hi k hk => dis i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)
    rw [shuffleT (mm (insert j I)) a b (hp j), Finset.prod_insert hj, ← ih]
    set R := J a b fun M => ind (∀ x ∈ M, ∃ i ∈ I, p i x.1 x.2) * ∏ i ∈ I, G i (M.filter fun x => p i x.1 x.2) with hR
    have h1 : ∀ (k : ℕ) (e1 : Fin k → E) (s : Fin k → ℝ), ind (∀ i, p j (s i) (e1 i)) * J a b (fun M => ind (∀ x ∈ M, ¬ p j x.1 x.2) *
        (ind (∀ x ∈ ms s e1 + M, ∃ i ∈ insert j I, p i x.1 x.2) * ∏ i ∈ insert j I, G i ((ms s e1 + M).filter fun x => p i x.1 x.2))) = ind (∀ x ∈ ms s e1, p j x.1 x.2) * G j (ms s e1) * R := fun k e1 s => by
      by_cases hs : ∀ x ∈ ms s e1, p j x.1 x.2
      · rw [ind_t hs, ind_t (ms_forall.1 hs), one_mul, one_mul, hR, ← J_mul (mm I)]
        refine J_congr fun M => ?_
        by_cases hM : ∀ x ∈ M, ¬ p j x.1 x.2
        · rw [ind_t hM, one_mul, Finset.prod_insert hj]
          have f1 : (ms s e1 + M).filter (fun x => p j x.1 x.2) = ms s e1 := by
            rw [Multiset.filter_add, Multiset.filter_eq_self.2 hs, Multiset.filter_eq_nil.2 hM, add_zero]
          have f2 : ∀ i ∈ I, (ms s e1 + M).filter (fun x => p i x.1 x.2) = M.filter fun x => p i x.1 x.2 := fun i hi => by
            rw [Multiset.filter_add, Multiset.filter_eq_nil.2 fun x hx h => hj (by rw [dis j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) _ _ (hs x hx) h]; exact hi), zero_add]
          rw [f1, Finset.prod_congr rfl fun i hi => by rw [f2 i hi]]
          have e : ind (∀ x ∈ ms s e1 + M, ∃ i ∈ insert j I, p i x.1 x.2) = ind (∀ x ∈ M, ∃ i ∈ I, p i x.1 x.2) := by
            refine congrArg ind (propext ⟨fun h x hx => ?_, fun h x hx => ?_⟩)
            · obtain ⟨i, hi, h2⟩ := h x (Multiset.mem_add.2 (Or.inr hx))
              rcases Finset.mem_insert.1 hi with rfl | hi
              · exact absurd h2 (hM x hx)
              · exact ⟨i, hi, h2⟩
            · rcases Multiset.mem_add.1 hx with hx | hx
              · exact ⟨j, Finset.mem_insert_self _ _, hs x hx⟩
              · obtain ⟨i, hi, h2⟩ := h x hx; exact ⟨i, Finset.mem_insert_of_mem hi, h2⟩
          rw [e]; ring
        · rw [ind_f hM, zero_mul, ind_f, zero_mul, mul_zero]
          intro h; push_neg at hM
          obtain ⟨x, hx, h2⟩ := hM
          obtain ⟨i, hi, h3⟩ := h x hx
          exact hj (by rw [dis j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) _ _ h2 h3]; exact hi)
      · rw [ind_f hs, ind_f fun h => hs (ms_forall.2 h)]; simp
    simp only [h1]
    unfold J
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun e1 => lintegral_mul_const _ (((hG j).indmul (hp j)) k e1)
end FH.HX.Sh
#print axioms FH.HX.Sh.shuffleT
#print axioms FH.HX.Sh.J_classes
