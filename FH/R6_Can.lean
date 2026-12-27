/-
FH.R6_Can: measurability on the histories of the path model `pmB`: canonical lists form a measurable set, so `HB d J` is measurably embedded in `Hs d`. (Used for every kernel: `Measure.comap` is zero otherwise.) No axioms, no `sorry`.
-/
import FH.PB_PM
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6
/-- a function that is determined by a measurable function with countable discrete values is measurable -/
theorem meas_fac {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ] {v : α → β} (hv : Measurable v) {f : α → γ}
    (h : ∀ a a', v a = v a' → f a = f a') : Measurable f := by
  classical
  intro s hs
  have : f ⁻¹' s = ⋃ b ∈ {b | ∃ a, v a = b ∧ f a ∈ s}, v ⁻¹' {b} := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_prop, exists_eq_right']
    exact ⟨fun ha => ⟨a, rfl, ha⟩, fun ⟨a', h1, h2⟩ => h a' a h1 ▸ h2⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hv (measurableSet_singleton b)
theorem set_fac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {v : α → β} (hv : Measurable v) {p : α → Prop}
    (h : ∀ a a', v a = v a' → (p a ↔ p a')) : MeasurableSet {a | p a} := by
  have := meas_fac hv (f := p) fun a a' e => propext (h a a' e)
  exact measurableSet_setOf.2 this
variable {d : ℕ} [NeZero d] {J : ℕ}
theorem hs_set {s : Set (Hs d)} (h : ∀ c, MeasurableSet {t : Fin c.1 → ℝ | (⟨c, t⟩ : Hs d) ∈ s}) : MeasurableSet s := MeasurableSpace.measurableSet_iInf.2 fun c => h c
theorem hs_meas {γ : Type*} [MeasurableSpace γ] {f : Hs d → γ} (h : ∀ c, Measurable fun t : Fin c.1 → ℝ => f ⟨c, t⟩) : Measurable f := fun s hs => hs_set fun c => h c hs
theorem mk_meas (c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d))) : Measurable fun t : Fin c.1 → ℝ => (⟨c, t⟩ : Hs d) := fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs c
section logic
variable {α : Type*} [MeasurableSpace α] {p q : α → Prop}
theorem mand (h : MeasurableSet {a | p a}) (h' : MeasurableSet {a | q a}) : MeasurableSet {a | p a ∧ q a} := h.inter h'
theorem mor (h : MeasurableSet {a | p a}) (h' : MeasurableSet {a | q a}) : MeasurableSet {a | p a ∨ q a} := h.union h'
theorem mnot (h : MeasurableSet {a | p a}) : MeasurableSet {a | ¬ p a} := h.compl
theorem mim (h : MeasurableSet {a | p a}) (h' : MeasurableSet {a | q a}) : MeasurableSet {a | p a → q a} := by
  have : {a | p a → q a} = {a | ¬ p a ∨ q a} := by ext a; exact imp_iff_not_or
  rw [this]; exact mor (mnot h) h'
theorem miff (h : MeasurableSet {a | p a}) (h' : MeasurableSet {a | q a}) : MeasurableSet {a | p a ↔ q a} := by
  have : {a | p a ↔ q a} = {a | (p a → q a) ∧ (q a → p a)} := by ext a; exact iff_def
  rw [this]; exact mand (mim h h') (mim h' h)
theorem mimp (r : Prop) (h : MeasurableSet {a | p a}) : MeasurableSet {a | r → p a} := mim (MeasurableSet.const r) h
theorem mall {ι : Sort*} [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) : MeasurableSet {a | ∀ i, p i a} := by
  have : {a | ∀ i, p i a} = ⋂ i, {a | p i a} := by ext a; simp
  rw [this]; exact MeasurableSet.iInter h
theorem mex {ι : Sort*} [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) : MeasurableSet {a | ∃ i, p i a} := by
  have : {a | ∃ i, p i a} = ⋃ i, {a | p i a} := by ext a; simp
  rw [this]; exact MeasurableSet.iUnion h
end logic
lemma mlt {n : ℕ} (i j : Fin n) : MeasurableSet {t : Fin n → ℝ | t i < t j} := measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
lemma meq {n : ℕ} (i j : Fin n) : MeasurableSet {t : Fin n → ℝ | t i = t j} := measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
theorem can_iff (ω : Hs d) : Can J ω ↔ (∀ i j, i < j → ω.2 i < ω.2 j ∨ ω.2 i = ω.2 j ∧ Encodable.encode (ω.1.2.2 i) < Encodable.encode (ω.1.2.2 j)) ∧ (∀ i, 0 < ω.2 i ∧ ω.2 i < J) ∧ (∀ i, gd (ω.1.2.2 i)) ∧
    ∀ i j, i ≠ j → ω.2 i = ω.2 j → ∀ u ∈ uo (ω.1.2.2 i), ∀ v ∈ uo (ω.1.2.2 j), u.1 ≠ v.1 :=
  ⟨fun h => ⟨fun i j k => (Prod.Lex.toLex_lt_toLex.1 (h.ord k)), h.tm, h.gd, h.dj⟩, fun h => ⟨fun i j k => Prod.Lex.toLex_lt_toLex.2 (h.1 i j k), h.2.1, h.2.2.1, h.2.2.2⟩⟩
theorem can_meas : MeasurableSet {ω : Hs d | Can J ω} := by
  refine hs_set fun c => ?_
  have e : {t : Fin c.1 → ℝ | (⟨c, t⟩ : Hs d) ∈ {ω : Hs d | Can J ω}} = {t | (∀ i j, i < j → t i < t j ∨ t i = t j ∧ Encodable.encode (c.2.2 i) < Encodable.encode (c.2.2 j)) ∧ (∀ i, 0 < t i ∧ t i < (J : ℝ)) ∧ (∀ i, gd (c.2.2 i)) ∧
    ∀ i j, i ≠ j → t i = t j → ∀ u ∈ uo (c.2.2 i), ∀ v ∈ uo (c.2.2 j), u.1 ≠ v.1} := Set.ext fun t => can_iff _
  rw [e]
  exact mand (mall fun i => mall fun j => mimp _ (mor (mlt i j) (mand (meq i j) (MeasurableSet.const _))))
    (mand (mall fun i => mand (measurableSet_lt measurable_const (measurable_pi_apply i)) (measurableSet_lt (measurable_pi_apply i) measurable_const))
      (mand (MeasurableSet.const _) (mall fun i => mall fun j => mimp _ (mim (meq i j) (MeasurableSet.const _)))))
theorem val_emb : MeasurableEmbedding (Subtype.val : HB d J → Hs d) := MeasurableEmbedding.subtype_coe can_meas
/-- integrals against a pulled back measure -/
theorem lint_val (μ : Measure (Hs d)) (F : Hs d → ℝ≥0∞) : ∫⁻ ω : HB d J, F ω.1 ∂μ.comap Subtype.val = ∫⁻ ω in {ω | Can J ω}, F ω ∂μ := by
  rw [← val_emb.lintegral_map, val_emb.map_comap]
  rw [show Set.range (Subtype.val : HB d J → Hs d) = {ω | Can J ω} from Subtype.range_val]
end FH.R6
#print axioms FH.R6.can_meas
#print axioms FH.R6.lint_val
