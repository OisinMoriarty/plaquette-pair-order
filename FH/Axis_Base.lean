/-
A scalar comparison of two expansions. The target path model is obtained
by freezing the three field factors at one. The target label law need
not be normalized. The target can carry extra zero labels.
-/
import FH.C_Defs
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}


def zero (M : PM) : PM :=
  {M with w := fun _ _ => 1, wi := fun _ _ _ => 1, wo := fun _ _ _ => 1}

def Law (L : Label M g) := IsFiniteMeasure L.π₀ ∧
  ∀ i, IsFiniteMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))

def Fresh (M : PM) (g R : ℝ) : Prop :=
  ∀ a, IsFiniteMeasure (M.trLaw a R (M.nT g R))

def Mass (F : Fam M g) : Prop := ∀ i, Law (F.lab i)

def Silent (L : Label M g) : Prop :=
  ∀ᵐ θ ∂L.π₀, ∀ ω G s y, L.f ω G θ s y = 0

def Mute (L : Label M g) (A : Set L.Θ₀) : Prop :=
  ∀ θ, θ ∉ A → ∀ ω G s, L.f ω G θ s 0 = 0

/-- Drop a zero-coefficient part of the auxiliary law. The scale r in
the measure cancels its reciprocal in the coefficient. -/
def crop (L : Label M g) (A : Set L.Θ₀) (r a : ℝ) : Label (zero M) g where
  S := L.S
  m := L.m
  Θ₀ := L.Θ₀
  π₀ := ENNReal.ofReal r • L.π₀.restrict A
  marks := L.marks
  nF := L.nF
  x := L.x
  r := L.r
  f ω G θ s _ := L.f ω G θ s 0 / (r : ℂ)
  A := a

def Match (L : Label M g) (K : Label (zero M) g) : Prop :=
  ∃ (A : Set L.Θ₀) (r a : ℝ), MeasurableSet A ∧ 0 < r ∧ Mute L A ∧ K = crop L A r a

structure Family (F : Fam M g) (H : Fam (zero M) g) where
  e : F.ι ↪ H.ι
  pair : ∀ i, Match (F.lab i) (H.lab (e i))
  tail : ∀ i, i ∉ Set.range e → Silent (H.lab i)

structure Energy (U : Pot M) (V : Pot (zero M)) where
  e : U.ι ↪ V.ι
  sup : ∀ i, U.sup i = V.sup (e i)
  gen : ∀ i, U.gen i = V.gen (e i)
  val : ∀ i ω G y, U.val i ω G 0 = V.val (e i) ω G y
  tail : ∀ i, i ∉ Set.range e → ∀ ω G y, V.val i ω G y = 0

variable {L : Label M g} {K : Label (zero M) g}

theorem Law.pi (h : Law L) : IsFiniteMeasure L.π := by
  haveI := h.1
  haveI := h.2
  unfold Label.π
  infer_instance

theorem Silent.full (h : Silent L) :
    ∀ᵐ θ ∂L.π, ∀ ω G y, L.f ω G θ.1 θ.2 y = 0 :=
  (Measure.quasiMeasurePreserving_fst.ae h).mono fun θ he ω G y => he ω G θ.2 y

theorem Match.shape (h : Match L K) :
    L.S = K.S ∧ L.m = K.m ∧ L.anchor = K.anchor := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

theorem Match.elig (h : Match L K) (W : ℕ) :
    Elig W L ↔ Elig W K := by
  unfold Elig
  rw [h.shape.2.1]

theorem Match.tS (h : Match L K) (R : ℝ) (W : ℕ) :
    FH.C.tS R W L = FH.C.tS R W K := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  unfold C.tS
  exact if_congr Iff.rfl rfl rfl

theorem Match.law (h : Match L K) (hl : Law L) : Law K := by
  obtain ⟨A,r,a,_,_,_,rfl⟩ := h
  haveI := hl.1
  exact ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top,hl.2⟩
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Match.law
