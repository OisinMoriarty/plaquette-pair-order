/-
FH.PF_Sn2: **Step 3 of Theorem C.5**: `single`: "true label + dummy = failed + true residual + dummy residual" for one eligible label with all other components fixed. No axioms, no `sorry`.
-/
import FH.PF_Sng
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.PB FH.R5 FH.R6 FH.BR Classical
/-- exchange of the last two variables -/
def exE (A B C : Type) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] : (A × B) × C ≃ᵐ (A × C) × B where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
theorem exE_mp {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (τ : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    MeasurePreserving (exE A B C) ((μ.prod ν).prod τ) ((μ.prod τ).prod ν) := by
  refine ⟨(exE A B C).measurable, ?_⟩
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × B) × C ≃ᵐ A × B × C) ((μ.prod ν).prod τ) (μ.prod (ν.prod τ)) := ⟨MeasurableEquiv.measurable _, Measure.prodAssoc_prod⟩
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × C) × B ≃ᵐ A × C × B) ((μ.prod τ).prod ν) (μ.prod (τ.prod ν)) := ⟨MeasurableEquiv.measurable _, Measure.prodAssoc_prod⟩
  have h3 : MeasurePreserving (Prod.map id Prod.swap : A × B × C → A × C × B) (μ.prod (ν.prod τ)) (μ.prod (τ.prod ν)) := (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  exact ((h2.symm _).comp (h3.comp h1)).map_eq
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {y : Fld} {U : Pot M} {F : Fam M g} {E : M.Hist → ML M → ℂ} {Go : ML M}
section terms
variable {L : Label M g} (hL : IsProbabilityMeasure L.π) {R : ℝ} (hT : IsProbabilityMeasure (M.trLaw L.anchor R (M.nT g R)))
include hL hT in
theorem t_fail (W : ℕ) : t1 E Go (failed R W L) y = ∫ p : L.Θ × Tr M (M.nT g R), ∫ ω, E ω (L.marks p.1.1 ∪ Go) * (L.f ω (L.marks p.1.1 ∪ Go) p.1.1 p.1.2 y * (M.fail g p.2 ω (L.marks p.1.1 ∪ Go) : ℂ)) ∂M.mu g (L.marks p.1.1 ∪ Go) ∂L.π.prod (M.trLaw L.anchor R (M.nT g R)) := by
  have h1 := measurePreserving_funUnique (M.trLaw L.anchor R (M.nT g R)) Unit
  have h2 := (MeasurePreserving.id L.π).prod h1
  have e := h2.integral_comp (MeasurableEquiv.measurableEmbedding ((MeasurableEquiv.refl L.Θ).prodCongr (MeasurableEquiv.funUnique Unit (Tr M (M.nT g R)))))
    (fun p : L.Θ × Tr M (M.nT g R) => ∫ ω, E ω (L.marks p.1.1 ∪ Go) * (L.f ω (L.marks p.1.1 ∪ Go) p.1.1 p.1.2 y * (M.fail g p.2 ω (L.marks p.1.1 ∪ Go) : ℂ)) ∂M.mu g (L.marks p.1.1 ∪ Go))
  rw [← e]; rfl
variable (h0 : IsProbabilityMeasure L.π₀) (hs : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))))
include h0 hs hT in
theorem t_tru (W j : ℕ) (ε : ℝ) : t1 E Go (trueRes U F R W j ε L) y = ∫ p : L.Θ × Tr M (M.nT g R), ∫ ω, E ω (L.marks p.1.1 ∪ Go) * (L.f ω (L.marks p.1.1 ∪ Go) p.1.1 p.1.2 y *
    ∑ i, fs g p.2 i ω (L.marks p.1.1 ∪ Go) * resF U F R W j (p.2.2 i) y ω (L.marks p.1.1 ∪ Go)) ∂M.mu g (L.marks p.1.1 ∪ Go) ∂L.π.prod (M.trLaw L.anchor R (M.nT g R)) := by
  have h2 := exE_mp L.π₀ (M.trLaw L.anchor R (M.nT g R)) (Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))
  have e := h2.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : L.Θ × Tr M (M.nT g R) => ∫ ω, E ω (L.marks p.1.1 ∪ Go) * (L.f ω (L.marks p.1.1 ∪ Go) p.1.1 p.1.2 y *
      ∑ i, fs g p.2 i ω (L.marks p.1.1 ∪ Go) * resF U F R W j (p.2.2 i) y ω (L.marks p.1.1 ∪ Go)) ∂M.mu g (L.marks p.1.1 ∪ Go))
  unfold Label.π; rw [← e]; rfl
include hT in
theorem t_dum (W j : ℕ) (c₀ ε : ℝ) (hn : ¬ M.has (M.B L.anchor (4 * R)) Go) : t1 E Go (dumRes U F R W j c₀ ε L) y = ∫ q, ∫ ω, E ω Go * (-∑ i, GAi U L y q i ω Go * resF U F R W j (q.2 i) y ω Go) ∂M.mu g Go ∂M.trLaw L.anchor R (M.nT g R) := by
  unfold t1 Label.π
  have e : ∀ θ : (dumRes U F R W j c₀ ε L).Θ, ∫ ω, E ω ((dumRes U F R W j c₀ ε L).marks θ.1 ∪ Go) * (dumRes U F R W j c₀ ε L).f ω ((dumRes U F R W j c₀ ε L).marks θ.1 ∪ Go) θ.1 θ.2 y ∂M.mu g ((dumRes U F R W j c₀ ε L).marks θ.1 ∪ Go) =
      ∫ ω, E ω Go * (-∑ i, GAi U L y θ.1 i ω Go * resF U F R W j (θ.1.2 i) y ω Go) ∂M.mu g Go := fun θ => by
    have em : (dumRes U F R W j c₀ ε L).marks θ.1 ∪ Go = Go := Finset.empty_union Go
    rw [em]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ * excl L R ω Go _ = _
    unfold excl; rw [if_neg hn]
  simp only [e]
  haveI : ∀ i : (dumRes U F R W j c₀ ε L).nF, IsProbabilityMeasure (M.trLaw ((dumRes U F R W j c₀ ε L).x i) ((dumRes U F R W j c₀ ε L).r i) (M.nT g ((dumRes U F R W j c₀ ε L).r i))) := fun i => i.elim
  haveI : IsProbabilityMeasure (dumRes U F R W j c₀ ε L).π₀ := hT
  have h := integral_fun_fst (μ := (dumRes U F R W j c₀ ε L).π₀) (ν := Measure.pi fun i => M.trLaw ((dumRes U F R W j c₀ ε L).x i) ((dumRes U F R W j c₀ ε L).r i) (M.nT g ((dumRes U F R W j c₀ ε L).r i)))
    (fun q : Tr M (M.nT g R) => ∫ ω, E ω Go * (-∑ i, GAi U L y q i ω Go * resF U F R W j (q.2 i) y ω Go) ∂M.mu g Go)
  refine h.trans ?_
  rw [measureReal_univ_eq_one, one_smul]; rfl
theorem t_D {W : ℕ} (c₀ : ℝ) (a : {a : F.ι // Elig W (F.lab a)}) (hn : ¬ M.has (M.B (F.lab a.1).anchor (4 * R)) Go) : t1 E Go (Particle.asLabel U F R W c₀ (.inr a)) y =
    ∫ ω, E ω Go * (-∫ q, ∑ i, GAi U (F.lab a.1) y q i ω Go ∂M.trLaw (F.lab a.1).anchor R (M.nT g R)) ∂M.mu g Go := by
  set D := Particle.asLabel U F R W c₀ (.inr a) with hD
  haveI : ∀ i : D.nF, IsProbabilityMeasure (M.trLaw (D.x i) (D.r i) (M.nT g (D.r i))) := fun i => Empty.elim i
  haveI : IsProbabilityMeasure D.π₀ := Measure.dirac.isProbabilityMeasure
  haveI : IsProbabilityMeasure D.π := by unfold Label.π; infer_instance
  have e : ∀ θ : D.Θ, ∫ ω, E ω (D.marks θ.1 ∪ Go) * D.f ω (D.marks θ.1 ∪ Go) θ.1 θ.2 y ∂M.mu g (D.marks θ.1 ∪ Go) =
      ∫ ω, E ω Go * (-∫ q, ∑ i, GAi U (F.lab a.1) y q i ω Go ∂M.trLaw (F.lab a.1).anchor R (M.nT g R)) ∂M.mu g Go := fun θ => by
    have em : D.marks θ.1 ∪ Go = Go := Finset.empty_union Go
    rw [em]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ * -excl (F.lab a.1) R ω Go _ = _
    unfold excl; rw [if_neg hn]
  unfold t1; simp only [e]
  rw [integral_const, measureReal_univ_eq_one, one_smul]
end terms
end FH.PF
#print axioms FH.PF.t_fail
#print axioms FH.PF.t_tru
#print axioms FH.PF.t_dum
#print axioms FH.PF.t_D
