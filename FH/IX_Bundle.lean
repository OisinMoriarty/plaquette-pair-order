/-
Finite products of auxiliary laws preserve the exceptional-set property.
The raw cluster construction separates the flag product from eligibility.
-/
import FH.IX_Ratio
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

variable {n : ℕ} {A B : Fin n → Label M g} {X Y : Finset M.Cell}

def bundle (X : Finset M.Cell) (A : Fin n → Label M g) : Label M g where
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

theorem Laws.many (X : Finset M.Cell) (h : ∀ i, Laws (A i)) : Laws (bundle X A) := by
  haveI : ∀ i, IsFiniteMeasure (A i).π₀ := fun i => (h i).aux
  refine ⟨?_,fun i => (h i.1).flag i.2⟩
  dsimp only [bundle]
  infer_instance

theorem packed (e : X = Y) (h : ∀ i, SameLab (A i) (B i)) :
    SameLab (bundle X A) (bundle Y B) := by
  subst Y
  choose m hm hp hb using fun i => (h i).2
  have he := funext hb
  subst B
  have hl := fun i => (h i).1
  haveI : ∀ i, IsFiniteMeasure (A i).π₀ := fun i => (hl i).aux
  refine ⟨Laws.many X hl,fun θ => Finset.univ.biUnion fun i => m i (θ i),?_,
    fun θ => Physical.pack (fun i => hp i (θ i)),rfl⟩
  have hg : ∀ᵐ θ ∂(bundle X A).π₀, ∀ i, m i (θ i) = (A i).marks (θ i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun i => (A i).π₀) i).ae (hm i)
  filter_upwards [hg] with θ ht
  exact Finset.biUnion_congr rfl fun i _ => ht i

end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.packed
