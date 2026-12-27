/-
Raw particle lists and their connectivity. The admissibility predicate
itself is unchanged, including for dummy particles.
-/
import FH.IX_Bundle
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

variable {m : ∀ a, (F.lab a).Θ₀ → ML M}

def Raw (F : Fam M g) (W : ℕ) := Σ n : ℕ, Fin n → Particle F W
instance (F : Fam M g) (W : ℕ) : Countable (Raw F W) := by unfold Raw; infer_instance

def passing (F : Fam M g) (R : ℝ) (W : ℕ) (c : Raw F W) : Prop := 2 ≤ c.1 ∧
  (∀ i j, Relation.ReflTransGen
    (fun a b => ¬ Disjoint (tS R W (c.2 a).lab) (tS R W (c.2 b).lab)) i j) ∧
  ∀ i j, i ≠ j → (c.2 i).tru = true → (c.2 j).tru = true →
    Disjoint (c.2 i).lab.S (c.2 j).lab.S

theorem admission (F : Fam M g) (m : ∀ a, (F.lab a).Θ₀ → ML M) (R : ℝ) (W : ℕ) :
    passing (patch F m) R W = passing F R W := by
  have hs (p : Particle F W) :
      (Particle.lab (F:=patch F m) (W:=W) p).S = p.lab.S := by cases p <;> rfl
  have ht (p : Particle F W) :
      tS R W (Particle.lab (F:=patch F m) (W:=W) p) = tS R W p.lab := by cases p <;> rfl
  have hu (p : Particle F W) :
      Particle.tru (F:=patch F m) (W:=W) p = p.tru := by cases p <;> rfl
  funext c
  dsimp only [passing]
  simp only [hs,ht,hu]

theorem particle (h : ∀ a, SameLab (F.lab a) ((patch F m).lab a))
    (U : Pot M) (R : ℝ) (W : ℕ) (c₀ : ℝ) (p : Particle F W) :
    SameLab (p.asLabel U F R W c₀) (Particle.asLabel U (patch F m) R W c₀ p) := by
  rcases p with a|a
  · exact h a
  · have he := (h a.1).term U R
    refine ⟨⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac ())),fun i => i.elim⟩,
      fun _ => ∅,Filter.EventuallyEq.rfl,fun _ => Physical.refl _ _,?_⟩
    dsimp only [Particle.asLabel,edit]
    rw [he]
    rfl

def group (U : Pot M) (F : Fam M g) (R : ℝ) (W : ℕ) (c₀ : ℝ) (c : Raw F W) :
    Label M g := bundle (Finset.univ.biUnion fun i => tS R W (c.2 i).lab)
      (fun i => (c.2 i).asLabel U F R W c₀)

theorem clustered (h : ∀ a, SameLab (F.lab a) ((patch F m).lab a))
    (U : Pot M) (R : ℝ) (W : ℕ) (c₀ : ℝ) (c : Raw F W) :
    SameLab (group U F R W c₀ c) (group U (patch F m) R W c₀ c) := by
  refine packed ?_ (fun i => particle h U R W c₀ _)
  refine Finset.biUnion_congr rfl fun i _ => ?_
  cases c.2 i <;> rfl
end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.admission
#print axioms FH.RiskH.Audit.clustered
