/-
FH.R5_Cls: **the class of path models of Part C with ALL clauses that the proofs of C.7 to C.10 use.** `Mod5` = `FH.PB.Mod2` and
 (geometry, `Gx`) `cell_card`: the bound `C_v ρ³` for balls about any CELL (l. 968; missing: FH.S3_C10 refutes C.10 without it); `col`: a ball contains the cells near its points;
 (locality, `Lx`) `agree` is monotone and reflexive; the interior density and the integrals against the kernel of `Q` read only what is near `Q`;
 (measurability, `Mx`) a σ-algebra on the finite mark lists for which everything is jointly measurable, finite kernels. The text never mentions the measurability in the marks (l. 1062: `N_{A,i}` is an integral over `θ_A`).
`Ok5`: Definition C.3 for ALMOST ALL auxiliary variables. `FH.C.Label.Ok` asks (C3) and the reading condition for every list of cubes, also for lists that are not trials; then the residual labels (kinds 4, 5) are not labels.
No axioms, no `sorry`.
-/
import FH.R5_Ana
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R5
open FH FH.C FH.PB FH.BR Classical

/-- geometry of cells: the clauses missing in `Geo` and `Bgeo` -/
structure Gx (M : PM) (Cv : ℝ) : Prop where
  /-- l. 968: "For `ρ ≥ 1` it has at most `C_v ρ³` cells", about a CELL -/
  cell_card : ∀ z ρ, 1 ≤ ρ → ((Finset.univ.filter fun z' => M.dist z z' ≤ ρ).card : ℝ) ≤ Cv * ρ ^ 3
  /-- a cell at distance `≤ D` from a cell of `B(a,ρ)` lies in `B(a,ρ+D)` -/
  col : ∀ a ρ D z z', 0 ≤ ρ → 0 ≤ D → z ∈ M.B a ρ → M.dist z z' ≤ D → z' ∈ M.B a (ρ + D)
/-- locality -/
structure Lx (M : PM) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) : Prop where
  amono : ∀ X X' ω ω', X ⊆ X' → agree X' ω ω' → agree X ω ω'
  arefl : ∀ X ω, agree X ω ω
  wiloc : ∀ Q X y ω ω', M.cells Q ⊆ X → agree X ω ω' → M.wi Q y ω = M.wi Q y ω'
  /-- the kernels of two histories that agree on `X ⊇ Q` give the same integral to a measurable function that reads `X`; for marks in `X` only: a unit elsewhere can coincide with an exterior action of one of the two histories, and then one kernel is zero -/
  kloc : ∀ Q X G p q, M.cells Q ⊆ X → (∀ z ∈ G, M.mcell z ∈ X) → Same M agree X p q → ∀ F : M.Hist → ℂ, Measurable F → (∀ ω ω', agree X ω ω' → F ω = F ω') →
    ∫ ω, F ω ∂M.ker g Q G (M.ext Q p.1 p.2) = ∫ ω, F ω ∂M.ker g Q G (M.ext Q q.1 q.2)
/-- measurability in the mark list, and finite kernels -/
structure Mx (M : PM) (mG : MeasurableSpace (ML M)) (g : ℝ) : Prop where
  un : Measurable fun p : ML M × ML M => p.1 ∪ p.2
  has : ∀ X, MeasurableSet {G : ML M | M.has X G}
  mker : Measurable fun p : M.Cb × ML M × M.Ext => M.ker g p.1 p.2.1 p.2.2
  mI : MeasurableSet {p : M.Cb × M.Hist × ML M | M.adm g p.1 (M.ext p.1 p.2.1 p.2.2)}
  kfin : ∀ Q G e, IsFiniteMeasure (M.ker g Q G e)
structure Mod5 (M : PM) (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ) (Kt : M.Hist → ℕ) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (C₅ R₁ : ℝ) : Prop
    extends Mod2 M Ki Kt g agree c C₅ R₁ where
  gx : Gx M c.Cv
  lx : Lx M g agree
  mx : Mx M mG g

/-- a cube of a trial list about `a` at radius `R` (the a.s. properties of `Geo.trial`) -/
structure TC (M : PM) (a : M.Pt) (R : ℝ) (Q : M.Cb) : Prop where
  s1 : R ≤ M.side Q
  s2 : M.side Q ≤ 2 * R
  sub : M.cells Q ⊆ M.B a (2 * R)
  deep : ∀ z ∈ M.B a (R / 20), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z
def TCl {M : PM} (a : M.Pt) (R : ℝ) {n : ℕ} (q : Tr M n) : Prop := ∀ k, TC M a R (q.2 k)

/-- **Definition C.3, for almost all auxiliary variables.** `gd` = good values of `Θ₀`; for the trial lists of the flags "good" is `TCl` -/
structure Ok5 {M : PM} {g : ℝ} (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (κ δ : ℝ) (L : Label M g) : Prop where
  conn : M.conn L.S
  m1 : 1 ≤ L.m
  prob : IsProbabilityMeasure L.π₀
  inside : ∀ θ, ∀ z ∈ L.marks θ, M.mcell z ∈ L.S
  res : ∀ i, M.B (L.x i) (16 * L.r i) ⊆ L.S
  dis : ∀ i j, i ≠ j → Disjoint (M.B (L.x i) (16 * L.r i)) (M.B (L.x j) (16 * L.r j))
  A0 : 0 ≤ L.A
  tri : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ∧ ∀ᵐ t ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)), TCl (L.x i) (L.r i) t
  gd : ∃ gd : L.Θ₀ → Prop, (∀ᵐ θ ∂L.π₀, gd θ) ∧ (∀ y, ∃ h : (M.Hist × ML M) × L.Θ → ℂ, Measurable h ∧ ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, L.f ω G θ s y = h ((ω, G), (θ, s))) ∧
    ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) →
    (∀ p q y, Same M agree L.S p q → L.f p.1 p.2 θ s y = L.f q.1 q.2 θ s y) ∧
    (∀ ω G y, ‖y‖ ≤ δ → ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(κ * M.kE (L.marks θ))) * L.ind ω G s) ∧
    (∀ ω G, DifferentiableOn ℂ (L.f ω G θ s) (Metric.ball 0 δ)) ∧
    ∀ ω G (y : Fin 4 → ℝ), (L.f ω G θ s fun i => (y i : ℂ)).im = 0
  mm : Measurable L.marks
/-- a label in the sense of `FH.C.Label.Ok` without flags -/
theorem Ok5.of_ok {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {agree} {κ δ : ℝ} {L : Label M g} (h : L.Ok agree κ δ) (hf : IsEmpty L.nF) (mm : Measurable L.marks)
    (mf : ∀ y, Measurable fun p : (M.Hist × ML M) × L.Θ => L.f p.1.1 p.1.2 p.2.1 p.2.2 y) : Ok5 mG agree κ δ L :=
  ⟨h.conn, h.m1, h.prob, h.inside, h.res, h.dis, h.A0, fun i => isEmptyElim i, ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun y => ⟨_, mf y, fun _ _ _ _ _ _ => rfl⟩, fun θ _ s _ =>
    ⟨fun p q y => h.reads p q θ s y, fun ω G y => h.C3 ω G θ s y, fun ω G => h.anal ω G θ s, fun ω G => h.real_ ω G θ s⟩⟩, mm⟩

/-- what is known at the start of stage `j` (`FH.PB.Start2` with `Ok5`) -/
structure Start5 {M : PM} {g : ℝ} (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  per : 200 * c.Rj R₀ j ≤ M.per
  lc : LCr M ok g (c.Rj R₀ j) U c.r₀ c.K c.Ccl c.ccl c.Clow
  lab : ∀ a, Ok5 mG agree c.κ (c.del R₀ j) (F.lab a) ∧ C10 c R₀ j (F.lab a)
  okm : ∀ a, Lok ok (F.lab a)
  pot : PotOkC agree c R₀ j U
  c17 : FH.C.C17 c R₀ j U
  B : BLe c F (c.lam R₀ j) 1

/-! ## geometry derived from the clauses -/
section geo
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {Kt : M.Hist → ℕ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ : ℝ}
theorem dist_ball (hM : Mod5 M mG Ki Kt g agree c C₅ R₁) {a : M.Pt} {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : M.Cell} (hx : x ∈ M.B a ρ) (hy : y ∈ M.B a ρ) : M.dist x y ≤ 2 * ρ + 1 :=
  (dist_le_diam hx hy).trans (hM.bgeo.ball a ρ hρ)
theorem Same.mono (hM : Mod5 M mG Ki Kt g agree c C₅ R₁) {X X' : Finset M.Cell} (h : X ⊆ X') {p q : M.Hist × ML M} (hs : Same M agree X' p q) : Same M agree X p q := by
  refine ⟨hM.lx.amono _ _ _ _ h hs.1, ?_⟩
  have := congrArg (fun F : Finset M.Mk => F.filter fun z => M.mcell z ∈ X) hs.2
  simp only [Finset.filter_filter] at this
  have e : ∀ G : ML M, (G.filter fun z => M.mcell z ∈ X' ∧ M.mcell z ∈ X) = G.filter fun z => M.mcell z ∈ X := fun G =>
    Finset.filter_congr fun z _ => ⟨fun h => h.2, fun h' => ⟨h h', h'⟩⟩
  rwa [e, e] at this
theorem Same.has {X : Finset M.Cell} {p q : M.Hist × ML M} (hs : Same M agree X p q) : M.has X p.2 ↔ M.has X q.2 := by
  have e : ∀ G : ML M, M.has X G ↔ (G.filter fun z => M.mcell z ∈ X).Nonempty := fun G => by
    unfold PM.has; constructor
    · rintro ⟨z, h1, h2⟩; exact ⟨z, Finset.mem_filter.2 ⟨h1, h2⟩⟩
    · rintro ⟨z, h⟩; exact ⟨z, (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩
  rw [e, e, hs.2]
theorem has_mono {X X' : Finset M.Cell} (h : X ⊆ X') {G : ML M} (hs : M.has X G) : M.has X' G := by obtain ⟨z, h1, h2⟩ := hs; exact ⟨z, h1, h h2⟩
/-- without a marker in `X`, the marks may be removed -/
theorem same_empty (hM : Mod5 M mG Ki Kt g agree c C₅ R₁) {X : Finset M.Cell} {ω : M.Hist} {G : ML M} (h : ¬ M.has X G) : Same M agree X (ω, G) (ω, ∅) := by
  refine ⟨hM.lx.arefl _ _, ?_⟩
  show G.filter _ = (∅ : Finset M.Mk).filter _
  rw [Finset.filter_empty]
  exact Finset.filter_eq_empty_iff.2 fun z hz hX => h ⟨z, hz, hX⟩
/-- a list of trials is a.s. good -/
theorem trLaw_ok (hM : Mod5 M mG Ki Kt g agree c C₅ R₁) (a : M.Pt) {R : ℝ} (hR : R₁ ≤ R) (hp : 200 * R ≤ M.per) (n : ℕ) :
    IsProbabilityMeasure (M.trLaw a R n) ∧ ∀ᵐ t ∂M.trLaw a R n, TCl a R t := by
  haveI : ∀ v, IsProbabilityMeasure (M.law v a R) := fun v => hM.geo.prob v a R hR hp
  have me : ∀ v : M.Conv, Measurable fun Q : Fin n → M.Cb => (v, Q) := fun v => measurable_const.prodMk measurable_id
  constructor
  · constructor
    unfold PM.trLaw
    rw [Measure.smul_apply, Measure.finset_sum_apply]
    simp only [Measure.map_apply (me _) MeasurableSet.univ, Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  · unfold PM.trLaw
    refine Measure.ae_smul_measure ?_ _
    rw [ae_iff, Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [← ae_iff]
    have h : ∀ᵐ Q ∂Measure.pi fun _ : Fin n => M.law v a R, ∀ k, TC M a R (Q k) := ae_all_iff.2 fun k => by
      have := (hM.geo.trial v a R hR hp).mono fun Q h => (⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ : TC M a R Q)
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => M.law v a R) k).ae this
    rw [ae_iff] at h ⊢
    set N := toMeasurable (Measure.pi fun _ : Fin n => M.law v a R) {Q | ¬ ∀ k, TC M a R (Q k)}
    have hN : MeasurableSet N := measurableSet_toMeasurable _ _
    have h0 : (Measure.pi fun _ : Fin n => M.law v a R) N = 0 := by rw [measure_toMeasurable]; exact h
    refine measure_mono_null (t := Prod.snd ⁻¹' N) (fun q hq => subset_toMeasurable _ _ hq) ?_
    rw [Measure.map_apply (me v) (measurable_snd hN)]
    exact h0
end geo
end FH.R5
