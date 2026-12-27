/-
Change only the analytic allowance on a label, without changing the
coefficient, law, support, eligibility, flags, or marker output.
-/
import FH.IX_Stage
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Price
open Classical FH.RiskH.Audit
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

def reprice (L : Label M g) (r : ℝ) : Label M g := {L with A := r}
def prices (F : Fam M g) (p : F.ι → ℝ) : Fam M g :=
  {F with lab := fun a => reprice (F.lab a) (p a)}
def LabelEq (L K : Label M g) := ∃ r, K = reprice L r
def FamEq (F H : Fam M g) := ∃ p, H = prices F p

theorem labels {ι : Type} [Countable ι] {A B : ι → Label M g}
    (h : ∀ a, LabelEq (A a) (B a)) :
    FamEq (M:=M) (g:=g) ⟨ι,A⟩ ⟨ι,B⟩ := by
  choose p hp using h
  exact ⟨p,congrArg (fun w => Fam.mk ι w) (funext hp)⟩

theorem bundled {n : ℕ} {A B : Fin n → Label M g} {X Y : Finset M.Cell}
    (e : X = Y) (h : ∀ i, LabelEq (A i) (B i)) :
    LabelEq (bundle X A) (bundle Y B) := by
  subst Y
  choose p hp using h
  have he := funext hp
  subst B
  exact ⟨_,rfl⟩

theorem same_admission (F : Fam M g) (m : F.ι → ℝ) (R : ℝ) (W : ℕ) :
    passing (prices F m) R W = passing F R W := by
  have hs (p : Particle F W) :
      (Particle.lab (F:=prices F m) (W:=W) p).S = p.lab.S := by cases p <;> rfl
  have ht (p : Particle F W) :
      tS R W (Particle.lab (F:=prices F m) (W:=W) p) = tS R W p.lab := by cases p <;> rfl
  have hu (p : Particle F W) :
      Particle.tru (F:=prices F m) (W:=W) p = p.tru := by cases p <;> rfl
  funext c
  dsimp only [passing]
  simp only [hs,ht,hu]

theorem part (m : F.ι → ℝ) (U : Pot M) (R : ℝ) (W : ℕ)
    (c d : ℝ) (p : Particle F W) :
    LabelEq (p.asLabel U F R W c) (Particle.asLabel U (prices F m) R W d p) := by
  rcases p with a|a
  · exact ⟨m a,rfl⟩
  · exact ⟨_,rfl⟩

theorem group_eq (m : F.ι → ℝ) (U : Pot M) (R : ℝ) (W : ℕ)
    (c d : ℝ) (a : Raw F W) :
    LabelEq (group U F R W c a) (group U (prices F m) R W d a) := by
  refine bundled ?_ (fun i => part m U R W c d _)
  refine Finset.biUnion_congr rfl fun i _ => ?_
  cases a.2 i <;> rfl
end FH.RiskH.Price
#print axioms FH.RiskH.Price.group_eq
