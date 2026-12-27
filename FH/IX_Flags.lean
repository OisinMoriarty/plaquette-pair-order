/-
Kinds 3, 4 and 5 preserve agreement of the coefficients for all draws
and agreement of the emitted marks on a set of full measure.
-/
import FH.IX_Ratio
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

theorem SameLab.hold (h : SameLab L K) (ht : Holds M g R) (W : ℕ) :
    SameLab (failed R W L) (failed R W K) := by
  obtain ⟨hl,m,hm,hphys,rfl⟩ := h
  exact ⟨⟨hl.full,fun _ => ht _⟩,fun θ => m θ.1,extend (L:=L) hm,fun θ => hphys θ.1,rfl⟩

theorem SameLab.real (h : SameLab L K) (hf : SameFam F H) (ht : Holds M g R)
    (U : Pot M) (W j : ℕ) (δ : ℝ) :
    SameLab (trueRes U F R W j δ L) (trueRes U H R W j δ K) := by
  obtain ⟨hl,m,hm,hphys,rfl⟩ := h
  haveI := hl.aux
  haveI := ht L.anchor
  have hp : IsFiniteMeasure (trueRes U F R W j δ L).π₀ := by
    dsimp only [trueRes]
    infer_instance
  refine ⟨⟨hp,hl.flag⟩,fun θ => m θ.1,Measure.quasiMeasurePreserving_fst.ae hm,fun θ => hphys θ.1,?_⟩
  unfold trueRes
  rw [residual hf]
  rfl

theorem SameLab.dum (h : SameLab L K) (hf : SameFam F H) (ht : Holds M g R)
    (U : Pot M) (W j : ℕ) (c₀ δ : ℝ) :
    SameLab (dumRes U F R W j c₀ δ L) (dumRes U H R W j c₀ δ K) := by
  obtain ⟨hl,m,hm,hphys,rfl⟩ := h
  have he := @SameLab.part M g L (edit L m) ⟨hl,m,hm,hphys,rfl⟩ U
  refine ⟨⟨ht L.anchor,fun i => i.elim⟩,fun _ => ∅,Filter.EventuallyEq.rfl,fun _ => Physical.refl _ _,?_⟩
  unfold dumRes
  rw [residual hf]
  dsimp only [edit]
  simp_rw [he]
  rfl
end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.SameLab.real
#print axioms FH.RiskH.Audit.SameLab.dum
