/-
FH.K_Dm: functions with countably many values, each on a measurable set (`Dm`), and pasting over them. Tool for the measurability of the rank rule. No axioms, no `sorry`.
-/
import FH.U_FMeas
import FH.W_Rank
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.K
open FH Classical
variable {Z : Type} [MeasurableSpace Z]

/-- countably many values, each taken on a measurable set -/
def Dm {α : Type*} (F : Z → α) : Prop := (Set.range F).Countable ∧ ∀ a, MeasurableSet {z | F z = a}

theorem Dm.pre {α : Type*} {F : Z → α} (h : Dm F) (S : Set α) : MeasurableSet {z | F z ∈ S} := by
  have e : {z | F z ∈ S} = ⋃ a ∈ (Set.range F ∩ S), {z | F z = a} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, exists_prop]
    exact ⟨fun hz => ⟨F z, ⟨⟨z, rfl⟩, hz⟩, rfl⟩, fun ⟨a, ⟨_, ha⟩, e⟩ => by rw [e]; exact ha⟩
  rw [e]
  exact MeasurableSet.biUnion (h.1.mono Set.inter_subset_left) fun a _ => h.2 a
theorem Dm.const {α : Type*} (a : α) : Dm (fun _ : Z => a) :=
  ⟨(Set.countable_singleton a).mono (by rintro _ ⟨z, rfl⟩; rfl), fun b => MeasurableSet.const _⟩
theorem Dm.comp {α β : Type*} {F : Z → α} (h : Dm F) (φ : α → β) : Dm fun z => φ (F z) :=
  ⟨(h.1.image φ).mono (by rintro _ ⟨z, rfl⟩; exact ⟨_, ⟨z, rfl⟩, rfl⟩), fun b => h.pre {a | φ a = b}⟩
/-- pasting: sets -/
theorem Dm.set {α : Type*} {F : Z → α} (h : Dm F) {p : α → Z → Prop} (hp : ∀ a, MeasurableSet {z | p a z}) : MeasurableSet {z | p (F z) z} := by
  have e : {z | p (F z) z} = ⋃ a ∈ Set.range F, ({z | F z = a} ∩ {z | p a z}) := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact ⟨fun hz => ⟨F z, ⟨z, rfl⟩, rfl, hz⟩, fun ⟨a, _, e, hz⟩ => by rw [e]; exact hz⟩
  rw [e]
  exact MeasurableSet.biUnion h.1 fun a _ => (h.2 a).inter (hp a)
/-- pasting: measurable functions -/
theorem Dm.meas {α β : Type*} [MeasurableSpace β] {F : Z → α} (h : Dm F) {G : α → Z → β} (hG : ∀ a, Measurable (G a)) : Measurable fun z => G (F z) z :=
  fun S hS => h.set (p := fun a z => G a z ∈ S) fun a => hG a hS
/-- pasting: `Dm` functions -/
theorem Dm.bind {α β : Type*} {F : Z → α} (h : Dm F) {G : α → Z → β} (hG : ∀ a, Dm (G a)) : Dm fun z => G (F z) z :=
  ⟨(h.1.biUnion fun a _ => (hG a).1).mono (by rintro _ ⟨z, rfl⟩; exact Set.mem_biUnion ⟨z, rfl⟩ ⟨z, rfl⟩), fun b => h.set (p := fun a z => G a z = b) fun a => (hG a).2 b⟩
theorem Dm.map2 {α β γ : Type*} {F : Z → α} {G : Z → β} (hF : Dm F) (hG : Dm G) (φ : α → β → γ) : Dm fun z => φ (F z) (G z) :=
  hF.bind (G := fun a z => φ a (G z)) fun a => hG.comp (φ a)
theorem Dm.pair {α β : Type*} {F : Z → α} {G : Z → β} (hF : Dm F) (hG : Dm G) : Dm fun z => (F z, G z) := hF.map2 hG Prod.mk
/-- truth values -/
theorem Dm.prop {p : Z → Prop} (h : MeasurableSet {z | p z}) : Dm p := by
  refine ⟨(Set.countable_range (fun b : Bool => (b = true : Prop))).mono ?_, fun q => ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases hz : p z
    · exact ⟨true, by simp [hz]⟩
    · exact ⟨false, by simp [hz]⟩
  · by_cases hq : q
    · simpa [hq] using h
    · have e : {z | p z = q} = {z | p z}ᶜ := by ext z; simp [hq]
      rw [e]; exact h.compl
theorem Dm.of_countable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] {F : Z → α} (h : Measurable F) : Dm F :=
  ⟨Set.to_countable _, fun a => h (measurableSet_singleton a)⟩
theorem Dm.ite {α : Type*} {p : Z → Prop} {_ : ∀ z, Decidable (p z)} {F G : Z → α} (hp : MeasurableSet {z | p z}) (hF : Dm F) (hG : Dm G) : Dm fun z => if p z then F z else G z := by
  have := (Dm.prop hp).bind (G := fun q z => if q then F z else G z) fun q => by by_cases hq : q <;> simpa [hq]
  convert this
theorem Dm.pi {α : Type*} : ∀ {n : ℕ} {F : Z → Fin n → α}, (∀ i, Dm fun z => F z i) → Dm F
  | 0, F, _ => by
    have : F = fun _ => Fin.elim0 := by funext z i; exact i.elim0
    rw [this]; exact .const _
  | n + 1, F, h => by
    have := (h 0).map2 (Dm.pi (F := fun z (i : Fin n) => F z i.succ) fun i => h i.succ) fun a (f : Fin n → α) => (Fin.cons a f : Fin (n + 1) → α)
    refine (?_ : _ = F) ▸ this
    funext z i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- a function on a finite set of names, equal to a constant outside -/
theorem Dm.fin {α : Type*} (S : Finset ℕ) (c : α) {F : Z → ℕ → α} (h : ∀ e ∈ S, Dm fun z => F z e) (h0 : ∀ z, ∀ e ∉ S, F z e = c) : Dm F := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have : F = fun _ _ => c := by funext z e; exact h0 z e (by simp)
    rw [this]; exact .const _
  | insert a S ha ih =>
    have := (h a (by simp)).map2 (ih (F := fun z e => if e = a then c else F z e) (fun e he => by
      have : e ≠ a := fun h => ha (h ▸ he)
      simpa [this] using h e (by simp [he])) fun z e he => by
        by_cases hea : e = a
        · simp [hea]
        · simp only [hea, if_false]; exact h0 z e (by simp [hea, he])) fun x (f : ℕ → α) e => if e = a then x else f e
    refine (?_ : _ = F) ▸ this
    funext z e; by_cases hea : e = a <;> simp [hea]
theorem Dm.filter {S : Finset ℕ} {p : Z → ℕ → Prop} {_ : ∀ z, DecidablePred (p z)} (h : ∀ e ∈ S, MeasurableSet {z | p z e}) : Dm fun z => S.filter (p z) := by
  have := (Dm.fin S False (F := fun z e => e ∈ S ∧ p z e) (fun e he => .prop (by simpa [he] using h e he)) (by intro z e he; simp [he])).comp fun q => S.filter q
  have e : (fun z => S.filter (p z)) = fun z => S.filter fun e => e ∈ S ∧ p z e := by funext z; ext e; simp +contextual
  rw [e]; convert this
theorem Dm.list {α β : Type*} (l : List β) {F : Z → β → α} (h : ∀ b, Dm fun z => F z b) : Dm fun z => l.map (F z) := by
  induction l with
  | nil => exact .const _
  | cons a l ih => exact (h a).map2 ih List.cons
theorem Dm.lfilter {β : Type*} (l : List β) {p : Z → β → Prop} {_ : ∀ z b, Decidable (p z b)} (h : ∀ b, MeasurableSet {z | p z b}) : Dm fun z => l.filter fun b => decide (p z b) := by
  induction l with
  | nil => exact .const _
  | cons a l ih =>
    have e : (fun z => (a :: l).filter fun b => decide (p z b)) = fun z => if p z a then a :: l.filter (fun b => decide (p z b)) else l.filter fun b => decide (p z b) := by
      funext z; by_cases hz : p z a <;> simp [hz]
    rw [e]; exact Dm.ite (h a) (ih.comp (List.cons a)) ih
theorem Dm.flatMap {α β : Type*} (l : List β) {F : Z → β → List α} (h : ∀ b, Dm fun z => F z b) : Dm fun z => l.flatMap (F z) := by
  simp only [List.flatMap_def]; exact (Dm.list l h).comp List.flatten
/-- finite sums, conditions over lists -/
theorem ms_forall_list {β : Type*} (l : List β) {p : β → Z → Prop} (h : ∀ b, MeasurableSet {z | p b z}) : MeasurableSet {z | ∀ b ∈ l, p b z} := by
  induction l with
  | nil => simp
  | cons a l ih => simpa [Set.setOf_and] using (h a).inter ih
theorem ms_exists_list {β : Type*} (l : List β) {p : β → Z → Prop} (h : ∀ b, MeasurableSet {z | p b z}) : MeasurableSet {z | ∃ b ∈ l, p b z} := by
  induction l with
  | nil => simp
  | cons a l ih => simpa [Set.setOf_or] using (h a).union ih
theorem ms_pairwise {β : Type*} (l : List β) {p : β → β → Z → Prop} (h : ∀ b b', MeasurableSet {z | p b b' z}) : MeasurableSet {z | l.Pairwise fun b b' => p b b' z} := by
  induction l with
  | nil => simp
  | cons a l ih => simpa [Set.setOf_and] using (ms_forall_list l (h a)).inter ih
theorem meas_list_sum {β : Type*} (l : List β) {f : β → Z → ℝ} (h : ∀ b, Measurable (f b)) : Measurable fun z => (l.map fun b => f b z).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using (h a).add ih
/-- an unordered real sum of countably many measurable functions is measurable -/
theorem meas_tsum {ι : Type} [Countable ι] {f : ι → Z → ℝ} (h : ∀ i, Measurable (f i)) : Measurable fun z => ∑' i, f i z := by
  have hs : MeasurableSet {z | Summable fun i => f i z} := by
    have e : {z | Summable fun i => f i z} = {z | ∑' i, ENNReal.ofReal |f i z| ≠ ⊤} := by
      ext z; simp only [Set.mem_setOf_eq]
      rw [← summable_abs_iff]
      exact ⟨fun s => (ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) s) ▸ ENNReal.ofReal_ne_top, fun s => by
        have := ENNReal.summable_toReal s
        refine this.congr fun i => ENNReal.toReal_ofReal (abs_nonneg _)⟩
    rw [e]
    exact (Measurable.ennreal_tsum fun i => (measurable_norm.comp (h i)).ennreal_ofReal) (measurableSet_singleton _).compl
  have e : (fun z => ∑' i, f i z) = fun z => if Summable fun i => f i z then (∑' i, ENNReal.ofReal (f i z)).toReal - (∑' i, ENNReal.ofReal (-f i z)).toReal else 0 := by
    funext z
    by_cases s : Summable fun i => f i z
    · rw [if_pos s]
      have p1 : Summable fun i => max (f i z) 0 := (s.abs.of_nonneg_of_le (fun i => le_max_right _ _) fun i => max_le (le_abs_self _) (abs_nonneg _))
      have p2 : Summable fun i => max (-f i z) 0 := (s.abs.of_nonneg_of_le (fun i => le_max_right _ _) fun i => max_le (neg_le_abs _) (abs_nonneg _))
      have a1 : ∀ g : ι → ℝ, (Summable fun i => max (g i) 0) → (∑' i, ENNReal.ofReal (g i)).toReal = ∑' i, max (g i) 0 := fun g hg => by
        have : ∀ i, ENNReal.ofReal (g i) = ENNReal.ofReal (max (g i) 0) := fun i => by
          rcases le_total (g i) 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
          · rw [max_eq_left h]
        simp only [this]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => le_max_right _ _) hg, ENNReal.toReal_ofReal (tsum_nonneg fun i => le_max_right _ _)]
      rw [a1 _ p1, a1 _ p2, ← p1.tsum_sub p2]
      refine tsum_congr fun i => ?_
      rcases le_total (f i z) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [if_neg s, tsum_eq_zero_of_not_summable s]
  rw [e]
  exact Measurable.ite hs ((Measurable.ennreal_tsum fun i => (h i).ennreal_ofReal).ennreal_toReal.sub (Measurable.ennreal_tsum fun i => (h i).neg.ennreal_ofReal).ennreal_toReal) measurable_const
end FH.K
