/-
FH.CN_Iso: **local isomorphism of two path models** (for C.11(d), l. 1268: "Φ^{[j]} is the same prefix for all tori"): `LocI`, a window `W` of the first model, its image `W'` in the second, and relations between centres, histories with marks, mark lists and trial cubes under which
balls, barycentres, trial laws, admission, one-cube kernels and densities correspond. `TrC μ μ' R`: transport of a law onto a law by a relation, strong enough for the integrals of ARBITRARY functions (no measurability of the integrands is needed, so none of (LC)).
Relations between potentials (`PR`), labels (`LR`), families (`FR`) on the window. FH.CN_IsoG, FH.CN_IsoL: they are preserved by a stage. No axioms, no `sorry`.
-/
import FH.C_Stmt
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.CN
open FH.C Classical
/-! ## transport of laws -/
section tr
variable {α β γ α' β' : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace α'] [MeasurableSpace β']
/-- measurable, measurable range, measurable left inverse -/
def ME (i : γ → α) : Prop := Measurable i ∧ MeasurableSet (Set.range i) ∧ ∃ l : α → γ, Measurable l ∧ ∀ c, l (i c) = c
theorem ME.emb {i : γ → α} (h : ME i) : MeasurableEmbedding i := by
  obtain ⟨h1, h2, l, h3, h4⟩ := h
  exact MeasurableEmbedding.of_measurable_inverse h1 h2 h3 h4
/-- `μ` and `μ'` are images of one probability law under two embeddings, and `R` holds almost surely -/
def TrC (μ : Measure α) (μ' : Measure β) (R : α → β → Prop) : Prop :=
  ∃ (γ : Type) (_ : MeasurableSpace γ) (ν : Measure γ) (_ : IsProbabilityMeasure ν) (i : γ → α) (i' : γ → β), ME i ∧ ME i' ∧ ν.map i = μ ∧ ν.map i' = μ' ∧ ∀ᵐ c ∂ν, R (i c) (i' c)
theorem TrC.int {μ : Measure α} {μ' : Measure β} {R : α → β → Prop} (h : TrC μ μ' R) {F : α → ℂ} {F' : β → ℂ} (hF : ∀ a b, R a b → F a = F' b) : ∫ a, F a ∂μ = ∫ b, F' b ∂μ' := by
  obtain ⟨γ, _, ν, _, i, i', h1, h2, rfl, rfl, h3⟩ := h
  rw [h1.emb.integral_map, h2.emb.integral_map]
  exact integral_congr_ae (h3.mono fun c hc => hF _ _ hc)
theorem TrC.mono {μ : Measure α} {μ' : Measure β} {R S : α → β → Prop} (h : TrC μ μ' R) (hS : ∀ a b, R a b → S a b) : TrC μ μ' S := by
  obtain ⟨γ, _, ν, _, i, i', h1, h2, h3, h4, h5⟩ := h
  exact ⟨γ, _, ν, ‹_›, i, i', h1, h2, h3, h4, h5.mono fun c => hS _ _⟩
theorem ME.id : ME (fun a : α => a) := ⟨measurable_id, by rw [show Set.range (fun a : α => a) = Set.univ from Set.range_id]; exact MeasurableSet.univ, fun a => a, measurable_id, fun _ => rfl⟩
theorem TrC.unit : TrC (Measure.dirac ()) (Measure.dirac ()) fun _ _ : Unit => True :=
  ⟨Unit, inferInstance, Measure.dirac (), inferInstance, _, _, ME.id, ME.id, Measure.map_id, Measure.map_id, Filter.Eventually.of_forall fun _ => trivial⟩
theorem ME.prodMap {δ : Type} [MeasurableSpace δ] {i : γ → α} {k : δ → β} (h : ME i) (h' : ME k) : ME (Prod.map i k) := by
  obtain ⟨h1, h2, l, h3, h4⟩ := h; obtain ⟨h1', h2', l', h3', h4'⟩ := h'
  exact ⟨h1.prodMap h1', by rw [Set.range_prodMap]; exact h2.prod h2', Prod.map l l', h3.prodMap h3', fun c => Prod.ext (h4 _) (h4' _)⟩
theorem TrC.prod {μ : Measure α} {μ' : Measure β} {R : α → β → Prop} (h : TrC μ μ' R) {κ : Measure α'} {κ' : Measure β'} {S : α' → β' → Prop} (h' : TrC κ κ' S) :
    TrC (μ.prod κ) (μ'.prod κ') fun p p' => R p.1 p'.1 ∧ S p.2 p'.2 := by
  obtain ⟨γ, _, ν, _, i, i', h1, h2, rfl, rfl, h5⟩ := h
  obtain ⟨δ, _, ν', _, k, k', g1, g2, rfl, rfl, g5⟩ := h'
  haveI := Measure.isProbabilityMeasure_map (μ := ν) h1.1.aemeasurable; haveI := Measure.isProbabilityMeasure_map (μ := ν) h2.1.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν') g1.1.aemeasurable; haveI := Measure.isProbabilityMeasure_map (μ := ν') g2.1.aemeasurable
  exact ⟨γ × δ, _, ν.prod ν', inferInstance, Prod.map i k, Prod.map i' k', h1.prodMap g1, h2.prodMap g2, (Measure.map_prod_map ν ν' h1.1 g1.1).symm, (Measure.map_prod_map ν ν' h2.1 g2.1).symm,
    (Measure.quasiMeasurePreserving_fst.ae h5).and (Measure.quasiMeasurePreserving_snd.ae g5)⟩
end tr
section pi
variable {I : Type} [Fintype I]
theorem ME.pi {γ α : I → Type} [∀ k, MeasurableSpace (γ k)] [∀ k, MeasurableSpace (α k)] {i : ∀ k, γ k → α k} (h : ∀ k, ME (i k)) : ME (fun (c : ∀ k, γ k) k => i k (c k)) := by
  choose h1 h2 l h3 h4 using h
  refine ⟨measurable_pi_lambda _ fun k => (h1 k).comp (measurable_pi_apply k), ?_, fun a k => l k (a k), measurable_pi_lambda _ fun k => (h3 k).comp (measurable_pi_apply k), fun c => funext fun k => h4 k _⟩
  have : Set.range (fun (c : ∀ k, γ k) k => i k (c k)) = Set.univ.pi fun k => Set.range (i k) := by
    ext a; constructor
    · rintro ⟨c, rfl⟩ k _; exact ⟨_, rfl⟩
    · intro ha; choose c hc using fun k => ha k trivial
      exact ⟨c, funext hc⟩
  rw [this]; exact MeasurableSet.univ_pi h2
theorem TrC.pi {α β : I → Type} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)] {μ : ∀ k, Measure (α k)} {μ' : ∀ k, Measure (β k)} {R : ∀ k, α k → β k → Prop} (h : ∀ k, TrC (μ k) (μ' k) (R k)) :
    TrC (Measure.pi μ) (Measure.pi μ') fun s s' => ∀ k, R k (s k) (s' k) := by
  choose γ m ν p i i' h1 h2 h3 h4 h5 using h
  have e : μ = fun k => (ν k).map (i k) := funext fun k => (h3 k).symm
  have e' : μ' = fun k => (ν k).map (i' k) := funext fun k => (h4 k).symm
  subst e e'
  haveI := fun k => Measure.isProbabilityMeasure_map (μ := ν k) (h1 k).1.aemeasurable; haveI := fun k => Measure.isProbabilityMeasure_map (μ := ν k) (h2 k).1.aemeasurable
  refine ⟨∀ k, γ k, inferInstance, Measure.pi ν, inferInstance, _, _, ME.pi h1, ME.pi h2, (Measure.pi_map_pi fun k => (h1 k).1.aemeasurable), (Measure.pi_map_pi fun k => (h2 k).1.aemeasurable), ?_⟩
  rw [ae_all_iff]; exact fun k => (Measure.quasiMeasurePreserving_eval ν k).ae (h5 k)
theorem ME.equiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) : ME e := ⟨e.measurable, by rw [e.surjective.range_eq]; exact MeasurableSet.univ, e.symm, e.symm.measurable, e.symm_apply_apply⟩
theorem ME.comp {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {i : β → α} {k : γ → β} (h : ME i) (h' : ME k) : ME (fun c => i (k c)) := by
  refine ⟨h.1.comp h'.1, ?_, ?_⟩
  · rw [show (fun c => i (k c)) = i ∘ k from rfl, Set.range_comp]; exact h.emb.measurableSet_image.2 h'.2.1
  · obtain ⟨-, -, l, h3, h4⟩ := h; obtain ⟨-, -, l', h3', h4'⟩ := h'
    exact ⟨fun a => l' (l a), h3'.comp h3, fun c => by show l' (l (i (k c))) = c; rw [h4, h4']⟩
/-- products over two index types with a bijection -/
theorem TrC.pie {I' : Type} [Fintype I'] (e : I ≃ I') {α : I → Type} {β : I' → Type} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)] {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)] {μ' : ∀ k, Measure (β k)}
    {R : ∀ k : I', α (e.symm k) → β k → Prop} (h : ∀ k, TrC (μ (e.symm k)) (μ' k) (R k)) :
    TrC (Measure.pi μ) (Measure.pi μ') fun s s' => ∀ k, R k (s (e.symm k)) (s' k) := by
  obtain ⟨γ, _, ν, _, i, i', h1, h2, h3, h4, h5⟩ := TrC.pi h
  let E := MeasurableEquiv.piCongrLeft α e.symm
  have mp := measurePreserving_piCongrLeft μ e.symm
  refine ⟨γ, _, ν, ‹_›, fun c => E (i c), i', (ME.equiv E).comp h1, h2, ?_, h4, h5.mono fun c hc k => ?_⟩
  · rw [← mp.map_eq, ← h3, Measure.map_map E.measurable h1.1]; rfl
  · have : E (i c) (e.symm k) = i c k := Equiv.piCongrLeft_apply_apply (P := α) e.symm (i c) k
    show R k (E (i c) (e.symm k)) (i' c k)
    rw [this]; exact hc k
end pi
/-! ## bijective relations and sums -/
/-- `r` is a bijection of `{P}` into `{P'}`-elements and back -/
structure BRel {ι ι' : Type} (r : ι → ι' → Prop) (P : ι → Prop) (P' : ι' → Prop) : Prop where
  tot : ∀ a, P a → ∃ a', r a a'
  tot' : ∀ a', P' a' → ∃ a, r a a'
  fn : ∀ a a' b', r a a' → r a b' → a' = b'
  ij : ∀ a b a', r a a' → r b a' → a = b
theorem BRel.tsum {ι ι' : Type} {r : ι → ι' → Prop} {P : ι → Prop} {P' : ι' → Prop} (h : BRel r P P') {E : Type} [AddCommMonoid E] [TopologicalSpace E] {f : ι → E} {f' : ι' → E}
    (h1 : ∀ a, f a ≠ 0 → P a) (h2 : ∀ a', f' a' ≠ 0 → P' a') (h3 : ∀ a a', r a a' → f a = f' a') : ∑' a, f a = ∑' a', f' a' := by
  let S : Set ι := {a | ∃ a', r a a'}
  let S' : Set ι' := {a' | ∃ a, r a a'}
  let e : S ≃ S' := {
    toFun := fun a => ⟨a.2.choose, a.1, a.2.choose_spec⟩
    invFun := fun a' => ⟨a'.2.choose, a'.1, a'.2.choose_spec⟩
    left_inv := fun a => Subtype.ext (h.ij _ _ _ (Exists.choose_spec (⟨a.1, a.2.choose_spec⟩ : ∃ x, r x a.2.choose)) a.2.choose_spec)
    right_inv := fun a' => Subtype.ext (h.fn _ _ _ (Exists.choose_spec (⟨a'.1, a'.2.choose_spec⟩ : ∃ x, r a'.2.choose x)) a'.2.choose_spec) }
  rw [← tsum_subtype_eq_of_support_subset (s := S) (f := f) (fun a ha => h.tot a (h1 a ha)), ← tsum_subtype_eq_of_support_subset (s := S') (f := f') (fun a ha => h.tot' a (h2 a ha)), ← e.tsum_eq]
  exact tsum_congr fun a => h3 _ _ a.2.choose_spec
/-! ## local isomorphism -/
/-- **a local isomorphism of `M` with `M'`** on the window `W`, for the rate `g` and radii in `[R₁,R₂]` -/
structure LocI (M M' : PM) (g R₁ R₂ : ℝ) where
  W : Finset M.Cell
  W' : Finset M'.Cell
  φ : M.Cell → M'.Cell
  inj : Set.InjOn φ W
  img : W.image φ = W'
  /-- centres -/
  AR : M.Pt → M'.Pt → Prop
  /-- histories with marks look the same in a set of cells -/
  HR : Finset M.Cell → M.Hist × ML M → M'.Hist × ML M' → Prop
  /-- mark lists -/
  MR : ML M → ML M' → Prop
  /-- cubes, with closed cells in `W` -/
  CR : M.Cb → M'.Cb → Prop
  HRm : ∀ X X' p p', X ⊆ X' → HR X' p p' → HR X p p'
  has : ∀ X p p', X ⊆ W → HR X p p' → (M.has X p.2 ↔ M'.has (X.image φ) p'.2)
  B1 : ∀ a a' ρ, AR a a' → M.B a ρ ⊆ W → M'.B a' ρ = (M.B a ρ).image φ
  B2 : ∀ a a' ρ, AR a a' → M'.B a' ρ ⊆ W' → M.B a ρ ⊆ W
  bary : ∀ X, X ⊆ W → X.Nonempty → AR (M.bary X) (M'.bary (X.image φ))
  M0 : MR ∅ ∅
  Mu : ∀ G G' H H', MR G G' → MR H H' → MR (G ∪ H) (G' ∪ H')
  cc : ∀ Q Q', CR Q Q' → M.cells Q ⊆ W ∧ M'.cells Q' = (M.cells Q).image φ
  nT : ∀ R, R₁ ≤ R → R ≤ R₂ → M.nT g R = M'.nT g R
  /-- **trial lists** correspond in law -/
  tr : ∀ a a' R, AR a a' → R₁ ≤ R → R ≤ R₂ → M.B a (2 * R) ⊆ W → ∀ n, IsProbabilityMeasure (M.trLaw a R n) ∧
    TrC (M.trLaw a R n) (M'.trLaw a' R n) fun q q' => ∀ i, CR (q.2 i) (q'.2 i) ∧ M.cells (q.2 i) ⊆ M.B a (2 * R) ∧ ∀ z ∈ M.B a (R / 20), 0 < M.depth (q.2 i) z
  /-- admission reads the closed cells -/
  adm : ∀ Q Q' p p', CR Q Q' → HR (M.cells Q) p p' → (M.adm g Q (M.ext Q p.1 p.2) ↔ M'.adm g Q' (M'.ext Q' p'.1 p'.2))
  wi : ∀ Q Q' p p' y, CR Q Q' → HR (M.cells Q) p p' → M.wi Q y p.1 = M'.wi Q' y p'.1
  /-- **one-cube kernels**: same integrals of functions that look at the histories in `X ⊇ Q` -/
  ker : ∀ Q Q' X p p' G G', CR Q Q' → M.cells Q ⊆ X → X ⊆ W → HR X p p' → MR G G' → (∀ z ∈ G, 0 < M.depth Q (M.mcell z)) → ∀ (F : M.Hist → ℂ) (F' : M'.Hist → ℂ),
    (∀ ω ω', HR X (ω, G) (ω', G') → F ω = F' ω') → ∫ ω, F ω ∂M.ker g Q G (M.ext Q p.1 p.2) = ∫ ω, F' ω ∂M'.ker g Q' G' (M'.ext Q' p'.1 p'.2)
variable {M M' : PM} {g R₁ R₂ : ℝ} (I : LocI M M' g R₁ R₂)
/-- corresponding trial lists about `a` -/
def TQ (a : M.Pt) (R : ℝ) {n n' : ℕ} (q : Tr M n) (q' : Tr M' n') : Prop := ∃ h : n = n', ∀ i, I.CR (q.2 i) (q'.2 (Fin.cast h i)) ∧ M.cells (q.2 i) ⊆ M.B a (2 * R) ∧ ∀ z ∈ M.B a (R / 20), 0 < M.depth (q.2 i) z
/-- potentials correspond on the window -/
structure PR (U : Pot M) (U' : Pot M') (r : U.ι → U'.ι → Prop) : Prop where
  bi : BRel r (fun u => U.sup u ⊆ I.W) (fun u' => U'.sup u' ⊆ I.W')
  sub : ∀ u u', r u u' → U.sup u ⊆ I.W ∧ U'.sup u' = (U.sup u).image I.φ
  val : ∀ u u', r u u' → ∀ p p', I.HR (U.sup u) p p' → ∀ y, U.val u p.1 p.2 y = U'.val u' p'.1 p'.2 y
/-- **labels correspond** -/
structure LR (L : Label M g) (L' : Label M' g) : Prop where
  sub : L.S ⊆ I.W
  S : L'.S = L.S.image I.φ
  ne : L.S.Nonempty
  m : L.m = L'.m
  ins : ∀ θ, ∀ z ∈ L.marks θ, M.mcell z ∈ L.S
  law : ∃ (r : L.Θ₀ → L'.Θ₀ → Prop) (e : L.nF ≃ L'.nF), TrC L.π₀ L'.π₀ r ∧
    (∀ k, I.AR (L.x (e.symm k)) (L'.x k) ∧ L.r (e.symm k) = L'.r k ∧ R₁ ≤ L'.r k ∧ L'.r k ≤ R₂ ∧ M.B (L.x (e.symm k)) (2 * L.r (e.symm k)) ⊆ L.S) ∧
    ∀ θ θ', r θ θ' → I.MR (L.marks θ) (L'.marks θ') ∧ ∀ (s : L.Smp) (s' : L'.Smp), (∀ k, TQ I (L.x (e.symm k)) (L.r (e.symm k)) (s (e.symm k)) (s' k)) →
      ∀ p p', I.HR L.S p p' → ∀ y, L.f p.1 p.2 θ s y = L'.f p'.1 p'.2 θ' s' y
/-- families correspond on the window -/
structure FR (F : Fam M g) (F' : Fam M' g) (r : F.ι → F'.ι → Prop) : Prop where
  bi : BRel r (fun a => (F.lab a).S ⊆ I.W) (fun a' => (F'.lab a').S ⊆ I.W')
  lab : ∀ a a', r a a' → LR I (F.lab a) (F'.lab a')
/-! ## first consequences -/
theorem dis {X Y : Finset M.Cell} (hX : X ⊆ I.W) (hY : Y ⊆ I.W) : Disjoint (X.image I.φ) (Y.image I.φ) ↔ Disjoint X Y := by
  constructor
  · intro h; exact Finset.disjoint_left.2 fun z h1 h2 => Finset.disjoint_left.1 h (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2)
  · intro h; refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h2
    exact Finset.disjoint_left.1 h hx (I.inj (hY hy) (hX hx) e ▸ hy)
theorem subW {X : Finset M.Cell} (h : X ⊆ I.W) : X.image I.φ ⊆ I.W' := by rw [← I.img]; exact Finset.image_subset_image h
theorem trQ {a a' R R'} (eR : R = R') (h : I.AR a a') (h1 : R₁ ≤ R) (h2 : R ≤ R₂) (hb : M.B a (2 * R) ⊆ I.W) : IsProbabilityMeasure (M.trLaw a R (M.nT g R)) ∧ TrC (M.trLaw a R (M.nT g R)) (M'.trLaw a' R' (M'.nT g R')) (TQ I a R) := by
  subst eR
  obtain ⟨h3, h4⟩ := I.tr a a' R h h1 h2 hb (M.nT g R)
  refine ⟨h3, ?_⟩
  have key : ∀ n', M.nT g R = n' → TrC (M.trLaw a R (M.nT g R)) (M'.trLaw a' R n') (TQ I a R) := by
    rintro n' rfl; exact h4.mono fun q q' h => ⟨rfl, h⟩
  exact key _ (I.nT R h1 h2)
/-- `U[Q]` -/
theorem on_eq {U : Pot M} {U' : Pot M'} {r} (h : PR I U U' r) {Q Q'} (hQ : I.CR Q Q') {X : Finset M.Cell} (hX : X ⊆ I.W) (n1 : ∀ u, ¬ Disjoint (U.sup u) (M.cells Q) → U.sup u ⊆ X) (n2 : ∀ u', ¬ Disjoint (U'.sup u') (M'.cells Q') → U'.sup u' ⊆ I.W')
    {p p'} (hp : I.HR X p p') (y) : U.on (M.cells Q) y p.1 p.2 = U'.on (M'.cells Q') y p'.1 p'.2 := by
  unfold Pot.on
  refine h.bi.tsum (fun u hu => (n1 u fun h => hu (if_pos h)).trans hX) (fun u hu => n2 u fun h => hu (if_pos h)) fun u u' huu => ?_
  obtain ⟨c1, c2⟩ := I.cc _ _ hQ
  obtain ⟨s1, s2⟩ := h.sub u u' huu
  rw [s2, c2]
  by_cases hd : Disjoint (U.sup u) (M.cells Q)
  · rw [if_pos hd, if_pos ((dis I s1 c1).2 hd)]
  · rw [if_neg hd, if_neg fun h' => hd ((dis I s1 c1).1 h')]; exact h.val u u' huu p p' (I.HRm _ _ _ _ (n1 u hd) hp) y
theorem I_eq {Q Q'} (hQ : I.CR Q Q') {p p'} (hp : I.HR (M.cells Q) p p') : M.I g Q p.1 p.2 = M'.I g Q' p'.1 p'.2 := by
  unfold PM.I; exact if_congr (I.adm Q Q' p p' hQ hp) rfl rfl
theorem fail_eq {a R} {n n' : ℕ} {q : Tr M n} {q' : Tr M' n'} (h : TQ I a R q q') {X} (hX : M.B a (2 * R) ⊆ X) {p p'} (hp : I.HR X p p') : M.fail g q p.1 p.2 = M'.fail g q' p'.1 p'.2 := by
  obtain ⟨rfl, h⟩ := h
  unfold PM.fail
  exact if_congr (forall_congr' fun i => not_congr (I.adm _ _ p p' (h i).1 (I.HRm _ _ _ _ ((h i).2.1.trans hX) hp))) rfl rfl
end FH.CN
#print axioms FH.CN.TrC.pie
#print axioms FH.CN.BRel.tsum
#print axioms FH.CN.on_eq
