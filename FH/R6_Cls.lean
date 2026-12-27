/-
FH.R6_Cls: **the class of path models of Part C with exactly the clauses that the proofs of C.7 to C.10 use** (`Mod6`). Against `FH.R5.Mod5`:
(C2) only for mark lists with the property `ok` whose marks are at depth `≥ side/6` (for every list it is false: FH.R6_NoC2); removed, because no proof of C.7 to C.10 uses them: (C1) (`Cut`), (C2) for the whole torus, finiteness of `μ_G`, "equal records agree off `Q`".
Every group of clauses is a structure of its own, so that each can be proved or named alone. No axioms, no `sorry`.
-/
import FH.R5_Cls
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6
open FH FH.C FH.PB FH.BR FH.R5 Classical

/-- **(C2)**, for the mark lists that occur -/
def Crude6 (M : PM) (Ki : M.Cb → M.Hist → ℕ) (ok : Finset M.Cell → ML M → Prop) (g Cn ys : ℝ) : Prop :=
  ∀ Q e G y, (G = ∅ ∨ ok (M.cells Q) G) → (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → ‖y‖ ≤ ys → 1 ≤ M.side Q → (g = 0 → M.net Q e = 0) →
    FH.B.gPow g (M.net Q e) * ∫⁻ ω, FHG.er (‖M.wi Q y ω‖ * Real.exp (Ki Q ω)) ∂M.ker g Q G e ≤ FHG.er (Real.exp (Cn * M.side Q ^ 3))
/-- the density in the field, and the count of interior moves -/
structure Den6 (M : PM) (Ki : M.Cb → M.Hist → ℕ) (C₅ : ℝ) : Prop where
  winz : ∀ Q ω, DifferentiableOn ℂ (fun y => M.wi Q y ω) (Metric.ball 0 (1 / 8))
  wchg : ∀ Q ω (y : Fld), ‖y‖ ≤ 1 / 8 → 1 ≤ M.side Q → ∃ ζ : ℂ, M.wi Q y ω = Complex.exp ζ ∧ ‖ζ‖ ≤ C₅ * ‖y‖ * (Ki Q ω + M.side Q ^ 3)
/-- measurability in the cube, the history and the record -/
structure Meas6 (M : PM) (Ki : M.Cb → M.Hist → ℕ) (g : ℝ) : Prop where
  Kmeas : ∀ Q, Measurable (Ki Q)
  mwi : ∀ y, Measurable fun p : M.Cb × M.Hist => M.wi p.1 y p.2
  mext : ∀ G, Measurable fun p : M.Cb × M.Hist => M.ext p.1 p.2 G
  mcells : ∀ z, MeasurableSet {Q | z ∈ M.cells Q}
/-- admission reads the cells of the cube -/
def Loc6 (M : PM) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) : Prop := ∀ Q X p q, M.cells Q ⊆ X → Same M agree X p q → M.adm g Q (M.ext Q p.1 p.2) = M.adm g Q (M.ext Q q.1 q.2)
/-- locality. Against `FH.R5.Lx`: `kloc` only for marks at positive depth in the cube. For marks of `X` outside the cube the clause is false: a unit at `(x,s)` changes the letters at `x` until the next action at `x`, and the next action can lie outside `X` for one of the two histories only -/
structure Lx6 (M : PM) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) : Prop where
  amono : ∀ X X' ω ω', X ⊆ X' → agree X' ω ω' → agree X ω ω'
  arefl : ∀ X ω, agree X ω ω
  wiloc : ∀ Q X y ω ω', M.cells Q ⊆ X → agree X ω ω' → M.wi Q y ω = M.wi Q y ω'
  kloc : ∀ Q X G p q, M.cells Q ⊆ X → (∀ z ∈ G, 0 < M.depth Q (M.mcell z)) → Same M agree X p q → ∀ F : M.Hist → ℂ, Measurable F → (∀ ω ω', agree X ω ω' → F ω = F ω') →
    ∫ ω, F ω ∂M.ker g Q G (M.ext Q p.1 p.2) = ∫ ω, F ω ∂M.ker g Q G (M.ext Q q.1 q.2)
structure Mod6 (M : PM) (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ) (ok : Finset M.Cell → ML M → Prop) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (C₅ R₁ : ℝ) : Prop where
  rate : 0 ≤ g ∧ g ≤ 1
  crude : Crude6 M Ki ok g c.Cn c.ys
  geo : Geo M c.Cv R₁
  bgeo : Bgeo M
  balg : Balg M
  bconn : ∀ a ρ, 1 ≤ ρ → M.conn (M.B a ρ)
  den : Den6 M Ki C₅
  ms : Meas6 M Ki g
  loc : Loc6 M g agree
  gx : Gx M c.Cv
  lx : Lx6 M g agree
  mx : Mx M mG g

/-! ## geometry derived from the clauses -/
section geo
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ : ℝ}
theorem dist_ball (hM : Mod6 M mG Ki ok g agree c C₅ R₁) {a : M.Pt} {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : M.Cell} (hx : x ∈ M.B a ρ) (hy : y ∈ M.B a ρ) : M.dist x y ≤ 2 * ρ + 1 :=
  (dist_le_diam hx hy).trans (hM.bgeo.ball a ρ hρ)
theorem Same.mono (hM : Mod6 M mG Ki ok g agree c C₅ R₁) {X X' : Finset M.Cell} (h : X ⊆ X') {p q : M.Hist × ML M} (hs : Same M agree X' p q) : Same M agree X p q := by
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
theorem same_empty (hM : Mod6 M mG Ki ok g agree c C₅ R₁) {X : Finset M.Cell} {ω : M.Hist} {G : ML M} (h : ¬ M.has X G) : Same M agree X (ω, G) (ω, ∅) := by
  refine ⟨hM.lx.arefl _ _, ?_⟩
  show G.filter _ = (∅ : Finset M.Mk).filter _
  rw [Finset.filter_empty]
  exact Finset.filter_eq_empty_iff.2 fun z hz hX => h ⟨z, hz, hX⟩
/-- a list of trials is a.s. good -/
theorem trLaw_ok (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (a : M.Pt) {R : ℝ} (hR : R₁ ≤ R) (hp : 200 * R ≤ M.per) (n : ℕ) :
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
end FH.R6
