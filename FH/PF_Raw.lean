/-
FH.PF_Raw: **Step 3 of Theorem C.5, one trial**: for a fixed good list of cubes and a trial `i`, the first summand of the true alternative and the first summand of the dummy have the same integral (`raw6`), from (C1). Against `FH.C.raw_singleton`:
hypotheses for ALMOST ALL auxiliary variables, and the integrability is proved. New clauses of the path model that the step uses: `Off` ("a function that reads outside `Q` is a function of the exterior record", also for the exterior weight). No axioms, no `sorry`.
-/
import FH.PF_Map
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.PB FH.R5 FH.R6 FH.BR Classical
/-- "so the factor `O` is a function of the exterior record" -/
structure Off (M : PM) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) : Prop where
  off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')
  wo : ∀ Q y ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → M.wo Q y ω = M.wo Q y ω'
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {y : Fld}
/-! ## potentials: the part that meets `Q` and the rest -/
/-- the functions whose support misses `X` -/
def offP (U : Pot M) (X : Finset M.Cell) (y : Fld) (ω : M.Hist) (G : ML M) : ℂ := ∑' i, if Disjoint (U.sup i) X then U.val i ω G y else 0
theorem tot_split {U : Pot M} {ω : M.Hist} {G : ML M} (h : Summable fun a => ‖U.val a ω G y‖) (X : Finset M.Cell) : U.tot y ω G = U.on X y ω G + offP U X y ω G := by
  have h1 : Summable fun a => (if Disjoint (U.sup a) X then 0 else U.val a ω G y) := Summable.of_norm_bounded h fun a => by split_ifs <;> simp
  have h2 : Summable fun a => (if Disjoint (U.sup a) X then U.val a ω G y else 0) := Summable.of_norm_bounded h fun a => by split_ifs <;> simp
  unfold Pot.tot Pot.on offP
  rw [← h1.tsum_add h2]
  exact tsum_congr fun a => by split_ifs <;> simp
/-- the clauses of `PotOkC` that matter for reading -/
def Rds (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (U : Pot M) : Prop := ∀ a p q y, Same M agree (U.sup a) p q → U.val a p.1 p.2 y = U.val a q.1 q.2 y
theorem offP_ext (ho : Off M agree) {U : Pot M} (hU : Rds agree U) {Q : M.Cb} {ω ω' : M.Hist} {G G' : ML M} (h : M.ext Q ω G = M.ext Q ω' G') : offP U (M.cells Q) y ω G = offP U (M.cells Q) y ω' G' :=
  tsum_congr fun a => by
    split_ifs with hd
    · exact hU a (ω, G) (ω', G') y (ho.off Q _ _ _ _ h _ hd)
    · rfl
/-- functions of the exterior record -/
def ofE (Q : M.Cb) (Φ : M.Hist → ML M → ℂ) (e : M.Ext) : ℂ := if h : ∃ p : M.Hist × ML M, M.ext Q p.1 p.2 = e then Φ h.choose.1 h.choose.2 else 0
theorem ofE_eq {Q : M.Cb} {Φ : M.Hist → ML M → ℂ} (h : ∀ ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → Φ ω G = Φ ω' G') (ω : M.Hist) (G : ML M) : ofE Q Φ (M.ext Q ω G) = Φ ω G := by
  have w : ∃ p : M.Hist × ML M, M.ext Q p.1 p.2 = M.ext Q ω G := ⟨(ω, G), rfl⟩
  unfold ofE; rw [dif_pos w]; exact h _ _ _ _ w.choose_spec
/-! ## one trial -/
section raw
variable (U : Pot M) (L : Label M g) {n : ℕ} (q : Tr M n) (i : Fin n)
/-- **One trial.** `X θ` = first summand of the true alternative, `Y` = that of the dummy -/
theorem raw6 (ev : Ev M mG g) (cut : Cut M g) (mk : Measurable fun p : ML M × M.Ext => M.ker g (q.2 i) p.1 p.2) (kf : ∀ G e, IsFiniteMeasure (M.ker g (q.2 i) G e)) (hL : LO mG agree y L)
    (Go : ML M) (h1 : ∀ z ∈ Go, M.mcell z ∉ M.cells (q.2 i)) (h2 : ∀ θ, ∀ z ∈ L.marks θ, 0 < M.depth (q.2 i) (M.mcell z))
    (o : M.Ext → ℂ) (X : L.Θ → M.Hist → ℂ) (Xh : L.Θ → M.Hist → ℂ) (mX : Measurable fun p : L.Θ × M.Hist => Xh p.1 p.2) (eX : ∀ᵐ θ ∂L.π, X θ = Xh θ) (Y : M.Hist → ℂ)
    (hX : ∀ᵐ θ ∂L.π, ∀ ω, X θ ω = o (M.ext (q.2 i) ω (L.marks θ.1 ∪ Go)) * (if M.adm g (q.2 i) (M.ext (q.2 i) ω (L.marks θ.1 ∪ Go)) then 1 else 0) * NI U L y q i θ ω)
    (hY : ∀ ω, Y ω = o (M.ext (q.2 i) ω Go) * GAi U L y q i ω Go * (M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω ∅)))
    (hD : ∀ e, M.adm g (q.2 i) e → (∃ ω, M.ext (q.2 i) ω Go = e) → Dint (g := g) U y (q.2 i) e ≠ 0)
    {B : ℝ} (iX : ∀ᵐ θ ∂L.π, Integrable (X θ) (M.mu g (L.marks θ.1 ∪ Go)) ∧ ∫ ω, ‖X θ ω‖ ∂M.mu g (L.marks θ.1 ∪ Go) ≤ B) (iY : Integrable Y (M.mu g Go)) :
    ∫ θ, ∫ ω, X θ ω ∂M.mu g (L.marks θ.1 ∪ Go) ∂L.π = ∫ ω, Y ω ∂M.mu g Go := by
  haveI := hL.prob
  set Q := q.2 i with hQ
  obtain ⟨ρ, sρ, real, hρ⟩ := cut.C1 Q Go h1
  have e1 : ∀ᵐ θ ∂L.π, ∫ ω, X θ ω ∂M.mu g (L.marks θ.1 ∪ Go) = ∫ e, ∫ ω, Xh θ ω ∂M.ker g Q (L.marks θ.1) e ∂ρ := by
    filter_upwards [iX, eX] with θ h h'
    rw [← h']; exact (hρ _ (h2 θ.1) _ h.1).2
  have eY := (hρ ∅ (by simp) Y (by simpa using iY)).2
  rw [Finset.empty_union] at eY
  rw [eY, integral_congr_ae e1]
  have mj : AEStronglyMeasurable (fun p : L.Θ × M.Ext => ∫ ω, Xh p.1 ω ∂M.ker g Q (L.marks p.1.1) p.2) (L.π.prod ρ) := by
    refine (meas_int (κ := fun p : L.Θ × M.Ext => M.ker g Q (L.marks p.1.1) p.2) (mk.comp ((hL.mm.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)) (fun _ => kf _ _) (f := fun (p : L.Θ × M.Ext) ω => Xh p.1 ω) ?_).aestronglyMeasurable
    exact mX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF : Integrable (fun p : L.Θ × M.Ext => ∫ ω, Xh p.1 ω ∂M.ker g Q (L.marks p.1.1) p.2) (L.π.prod ρ) := by
    refine (integrable_prod_iff mj).2 ⟨?_, ?_⟩
    · filter_upwards [iX, eX] with θ h h'
      have := (hρ _ (h2 θ.1) _ h.1).1
      rw [h'] at this; exact this
    · refine Integrable.of_bound mj.norm.integral_prod_right' B ?_
      filter_upwards [iX, eX] with θ h h'
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have c1 : Integrable (fun ω => ((‖X θ ω‖ : ℝ) : ℂ)) (M.mu g (L.marks θ.1 ∪ Go)) := h.1.norm.ofReal
      obtain ⟨a1, a2⟩ := hρ _ (h2 θ.1) _ c1
      have a3 : ∀ e, ∫ ω, ((‖X θ ω‖ : ℝ) : ℂ) ∂M.ker g Q (L.marks θ.1) e = ((∫ ω, ‖X θ ω‖ ∂M.ker g Q (L.marks θ.1) e : ℝ) : ℂ) := fun e => integral_complex_ofReal
      simp only [a3] at a1 a2
      rw [integral_complex_ofReal, integral_complex_ofReal] at a2
      have a2 := Complex.ofReal_injective a2
      have a1' : Integrable (fun e => ∫ ω, ‖X θ ω‖ ∂M.ker g Q (L.marks θ.1) e) ρ := by simpa using a1.re
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) a1' (Filter.Eventually.of_forall fun e => ?_)).trans (a2 ▸ h.2)
      dsimp only; rw [← h']; exact norm_integral_le_integral_norm _
  rw [integral_integral_swap hF]
  refine integral_congr_ae ?_
  filter_upwards [real] with e ⟨ω₀, he⟩
  let a : ℂ := if M.adm g Q e then 1 else 0
  have k1 : ∀ᵐ θ ∂L.π, ∫ ω, Xh θ ω ∂M.ker g Q (L.marks θ.1) e = o e * a * ∫ ω, NI U L y q i θ ω ∂M.ker g Q (L.marks θ.1) e := by
    filter_upwards [hX, eX] with θ h h'
    rw [← integral_const_mul, ← h']
    refine integral_congr_ae ?_
    filter_upwards [cut.glue Q (L.marks θ.1) Go e (h2 θ.1)] with ω hω
    rw [h ω, hω ω₀ he]
  have k2 : ∫ ω, Y ω ∂M.ker g Q ∅ e = o e * (if M.adm g Q e then Nint U L y q i e / Dint (g := g) U y Q e else 0) * Dint (g := g) U y Q e := by
    unfold Dint
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [cut.glue Q ∅ Go e (by simp)] with ω hω
    have := hω ω₀ he
    rw [Finset.empty_union] at this
    simp only [hY, GAi, this, ← hQ]; rfl
  rw [integral_congr_ae k1, integral_const_mul, k2]
  show o e * a * Nint U L y q i e = _
  by_cases ha : M.adm g Q e
  · have := hD e ha ⟨ω₀, he⟩
    simp only [a, if_pos ha]; field_simp
  · simp only [a, if_neg ha]; ring
end raw
end FH.PF
#print axioms FH.PF.raw6
#print axioms FH.PF.tot_split
