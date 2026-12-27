/-
The cluster image contains every connected tuple of represented
particles. In all remaining clusters one particle is silent.
-/
import FH.Axis_Particle
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}

namespace Family
variable (f : Family F H)

theorem one (m : Mass F) (u : Energy U V) (hw : White M)
    (c₀ : ℝ) (c : CIx F R W) :
    Match (cluster U F R W c₀ c) (cluster V H R W c₀ (f.clusters R W c)) := by
  refine Match.block ?_
    (fun i => m.particle U R W c₀ (c.1.2 i))
    (fun i => f.item m hw u R c₀ (c.1.2 i))
  exact Finset.biUnion_congr rfl fun i _ => (f.basic (c.1.2 i)).1.tS R W

theorem other (m : Mass H) (V : Pot (zero M)) (c₀ : ℝ) (c : CIx H R W)
    (ho : c ∉ Set.range (f.clusters R W)) :
    Silent (cluster V H R W c₀ c) := by
  obtain ⟨i,hi⟩ : ∃ i, c.1.2 i ∉ Set.range (f.particle W) := by
    by_contra! hx
    have hm : c.1 ∉ Set.range (f.lists W) :=
      sub_off (f.lists W) (p:=accepts F R W) (q:=accepts H R W) (f.accepts_iff R W) ho
    choose a ha using hx
    exact hm ⟨⟨c.1.1,a⟩,by
      change (⟨c.1.1,fun i => f.particle W (a i)⟩ : Σ n : ℕ, Fin n → Particle H W) = c.1
      rw [show (fun i => f.particle W (a i)) = c.1.2 from funext ha]⟩
  exact Silent.block (fun l => m.particle V R W c₀ (c.1.2 l))
    (Finset.univ.biUnion fun l => tS R W (c.1.2 l).lab) i
    (f.vacant (c.1.2 i) hi V R c₀)

end Family
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Family.one
#print axioms FH.RiskH.Axis.Family.other
