/-
Finiteness of the label laws throughout the construction, without
requiring a nonzero total mass for the comparison labels.
-/
import FH.Axis_Increment
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}


def block {n : ℕ} (X : Finset M.Cell) (A : Fin n → Label M g) : Label M g where
  S := X
  m := ∑ i, (A i).m
  Θ₀ := ∀ i, (A i).Θ₀
  π₀ := Measure.pi fun i => (A i).π₀
  marks θ := Finset.univ.biUnion fun i => (A i).marks (θ i)
  nF := Σ i, (A i).nF
  x a := (A a.1).x a.2
  r a := (A a.1).r a.2
  f ω G θ s y := ((n.factorial : ℂ)⁻¹) * ∏ i, (A i).f ω G (θ i) (fun k => s ⟨i,k⟩) y
  A := ((n.factorial : ℝ)⁻¹) * ∏ i, (A i).A

theorem Law.block {n : ℕ} {A : Fin n → Label M g} (X : Finset M.Cell)
    (h : ∀ i, Law (A i)) : Law (Axis.block X A) := by
  haveI : ∀ i, IsFiniteMeasure (A i).π₀ := fun i => (h i).1
  refine ⟨?_,fun i => (h i.1).2 i.2⟩
  dsimp only [Axis.block]
  infer_instance

theorem Mass.particle (h : Mass F) (U : Pot M) (R : ℝ) (W : ℕ)
    (c₀ : ℝ) (p : Particle F W) : Law (p.asLabel U F R W c₀) := by
  rcases p with a|a
  · exact h a
  · exact ⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac ())),fun i => i.elim⟩

theorem Mass.next (h : Mass F) (t : Fresh M g R)
    (U : Pot M) (W j : ℕ) (c₀ δ : ℝ) : Mass (newFam U F R W j c₀ δ) := by
  rintro (c|a|⟨i,a⟩)
  · exact Law.block _ (fun l => h.particle U R W c₀ (c.1.2 l))
  · exact h _
  · dsimp only [newFam]
    split_ifs
    · exact ⟨(h a.1).pi,fun _ => t _⟩
    · haveI := (h a.1).1
      haveI := t (F.lab a.1).anchor
      exact ⟨by dsimp only [trueRes]; infer_instance,(h a.1).2⟩
    · exact ⟨t _,fun i => i.elim⟩
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Mass.next
