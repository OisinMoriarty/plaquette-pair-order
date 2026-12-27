/-
The local comparison between an arbitrary history and a retained one
passes through all new flag types for almost every auxiliary list.
-/
import FH.Clip_NP_Inset_Residual
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6
open FH.R5 (TC TCl Ok5)
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.RiskH.NP.Part FH.RiskH.Part Classical
variable {k j : ℕ} {U : Pot M} {F : Fam M g} {L : Label M g}

variable (r : Context mG Ki ok agree c C₅ R₀ S j U F)
include r
local notation "RR" => c.Rj R₀ j
local notation "WW" => (2 ^ j : ℕ)

variable {i : F.ι} (hi : Elig (2 ^ j) (F.lab i))
include hi

theorem Context.failed :
    LLocal S agree (FH.C.failed RR WW (F.lab i)) := by
  obtain ⟨t,ht,hf⟩ := r.ih.2 i
  refine ⟨Gd (F.lab i) t,r.ind i ht,?_⟩
  intro θ hθ s hs ω ν hn ha G y
  exact congrArg₂ (· * ·)
    (hf θ.1 hθ.1 θ.2 hθ.2 ω ν hn (r.mono (r.large hi) ha) G y)
    (congrArg Complex.ofReal (r.fail (hs ()) ha G))

theorem Context.real :
    LLocal S agree (trueRes U F RR WW j (c.eps R₀ j) (F.lab i)) := by
  obtain ⟨t,ht,hf⟩ := r.ih.2 i
  have hq := r.tcl (F.lab i).anchor (M.nT g RR)
  haveI : IsProbabilityMeasure (F.lab i).π₀ := (r.pre.lab i).1.prob
  haveI := hq.1
  refine ⟨fun θ => t θ.1 ∧ TCl (F.lab i).anchor RR θ.2,
    (Measure.quasiMeasurePreserving_fst.ae ht).and (Measure.quasiMeasurePreserving_snd.ae hq.2),?_⟩
  intro θ hθ s hs ω ν hn ha G y
  dsimp only [trueRes] at *
  refine congrArg₂ (· * ·) (hf _ hθ.1 s hs ω ν hn (r.mono (r.large hi) ha) G y) ?_
  exact Finset.sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) (r.first hθ.2 ha G l) (r.res (hθ.2 l) hn ha G y)

theorem Context.dum :
    LLocal S agree (dumRes U F RR WW j c.c₀ (c.eps R₀ j) (F.lab i)) := by
  refine ⟨TCl (F.lab i).anchor RR (M:=M) (n:=M.nT g RR),(r.tcl _ _).2,?_⟩
  intro q hq _ _ ω ν hn ha G y
  dsimp only [dumRes] at *
  apply congrArg (excl (F.lab i) RR ω G)
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) (r.ratio hi hq l hn (r.ball (by linarith [r.pos]) ha) G y)
      (r.res (hq l) hn ha G y)

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.Context.real
#print axioms FH.RiskH.NP.Inset.Context.dum
#print axioms FH.RiskH.NP.Inset.Context.failed
#print axioms FH.RiskH.NP.Inset.Context.large
#print axioms FH.RiskH.NP.Inset.Context.fail
