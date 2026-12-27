/-
Inherited locality on arbitrary ordered clusters. The dependence on
auxiliary variables is almost-everywhere only, as in Ok5.
-/
import FH.Clip_NP_Inset_Labels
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

theorem Context.particle (p : Particle F WW) :
    LLocal S agree (p.asLabel U F RR WW c.c₀) ∧
      (p.asLabel U F RR WW c.c₀).S ⊆ tS RR WW p.lab ∧
      IsProbabilityMeasure (p.asLabel U F RR WW c.c₀).π₀ := by
  rcases p with a|a
  · refine ⟨r.ih.2 a,?_,(r.pre.lab a).1.prob⟩
    show (F.lab a).S ⊆ tS RR WW (F.lab a)
    unfold tS
    split
    · next h => exact r.large h
    · exact Finset.Subset.refl _
  · refine ⟨?_,?_,inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))⟩
    · refine ⟨fun _ => True,ae_of_all _ fun _ => trivial,?_⟩
      intro θ _ s _ ω ν hn ha G y
      exact congrArg Neg.neg (r.term a.2 hn (r.ball (by linarith [r.pos]) ha) G y)
    · show M.B (F.lab a.1).anchor (32*RR) ⊆ tS RR WW (F.lab a.1)
      rw [tS,if_pos a.2]

theorem Context.group (p : CIx F RR WW) :
    LLocal S agree (cluster U F RR WW c.c₀ p) := by
  obtain ⟨⟨n,p⟩,hp⟩ := p
  let A : Fin n → Label M g := fun i => (p i).asLabel U F RR WW c.c₀
  have h (i) : LLocal S agree (A i) := (r.particle (p i)).1
  haveI : ∀ i, IsProbabilityMeasure (A i).π₀ := fun i => (r.particle (p i)).2.2
  unfold LLocal at h
  choose t ht hf using h
  refine ⟨fun θ => ∀ i, t i (θ i),
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun i => (A i).π₀) i).ae (ht i),?_⟩
  intro θ hθ s hs ω ν hn ha G y
  apply congrArg (((n.factorial : ℂ)⁻¹) * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  exact hf i _ (hθ i) (fun k => s ⟨i,k⟩) (fun k => hs ⟨i,k⟩) ω ν hn
    (r.mono ((r.particle (p i)).2.1.trans
      (fun _ hz => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩)) ha) G y

theorem Context.new :
    ∀ i, LLocal S agree ((newFam U F RR WW j c.c₀ (c.eps R₀ j)).lab i) := by
  rintro (p|a|⟨k,a⟩)
  · exact r.group p
  · exact r.ih.2 _
  · dsimp only [newFam]
    split_ifs
    · exact r.failed a.2
    · exact r.real a.2
    · exact r.dum a.2

theorem Context.next :
    Reads S agree (U.add (Vpot U F RR WW j)) (newFam U F RR WW j c.c₀ (c.eps R₀ j)) := by
  refine ⟨?_,r.new⟩
  rintro (i|a)
  · exact r.ih.1 i
  · exact r.vlocal a

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.Context.next
