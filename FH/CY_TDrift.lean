/-
A trial-specific form of C.12(b). Displacement is only needed away from the trial faces.
-/
import FH.CY_TPulse
import FH.C_Cite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
variable {M : PM} {y : Fld} {U : Pot M} {F : Fam M 0} {L : Label M 0}
  {R c₀ ε : ℝ} {W n j : ℕ} {Q : M.Cb} {q : Tr M n}

def DrDeep (Q : M.Cb) (X : Finset M.Cell) := ∀ x ∈ X, 0 < M.depth Q x

def Internal (Q : M.Cb) (G : ML M) := ∀ z ∈ G, 0 < M.depth Q (M.mcell z)

def Neutral (G : ML M) := ∀ z ∈ G, ¬ M.isSrc z

structure Drift (M : PM) (y : Fld) where
  lift : M.Cb → M.Mk → ℂ
  eq : ∀ (Q : M.Cb) (h : M.Hist) (A : ML M), ∃ p : ℂ, p ≠ 0 ∧
    ∀ G : ML M, Internal Q G →
      ∀ᵐ ω ∂M.ker 0 Q G (M.ext Q h A),
        Neutral G ∧ M.wi Q y ω * (∏ z ∈ G, lift Q z) = p * M.wi Q 0 ω

def DrPoint (D : Drift M y) (L : Label M 0) (θ : L.Θ₀) :=
  ∀ Q, DrDeep Q L.S → Neutral (L.marks θ) →
    ∀ ω G s, L.f ω G θ s y = (∏ z ∈ L.marks θ, D.lift Q z) * L.f ω G θ s 0

def DrLabel (D : Drift M y) (L : Label M 0) :=
  ∀ᵐ θ ∂L.π₀, DrPoint D L θ

structure DrProps (L : Label M 0) : Prop where
  inside : ∀ θ z, z ∈ L.marks θ → M.mcell z ∈ L.S
  prob : IsProbabilityMeasure L.π₀

def DrTrial (R : ℝ) (L : Label M 0) :=
  ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ∀ i, DrDeep (q.2 i) L.S

structure DrSide (F : Fam M 0) (R : ℝ) (W : ℕ) : Prop where
  props : ∀ a, DrProps (F.lab a)
  sub : ∀ a, (F.lab a).S ⊆ tS R W (F.lab a)
  trial : ∀ a, Elig W (F.lab a) → DrTrial R (F.lab a)

structure DrStage (D : Drift M y) (U : Pot M) (F : Fam M 0) : Prop where
  free : Free y U
  lab : ∀ a, DrLabel D (F.lab a)

variable {D : Drift M y}

theorem DrLabel.products (h : DrLabel D L) {α : Type} [MeasurableSpace α] (μ : Measure α) :
    ∀ᵐ θ ∂L.π₀.prod μ, DrPoint D L θ.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem DrLabel.flags (h : DrLabel D L) : ∀ᵐ θ ∂L.π, DrPoint D L θ.1 := h.products _

#print axioms DrLabel.flags
end FH.CY
