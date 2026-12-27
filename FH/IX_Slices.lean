/-
A change of representative alters only the marks on a null set.
The other fields agree definitionally after selecting the replacement.
A cylinder extending a null set to the active flags is still null.
-/
import FH.IX_Physical
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

/-- The only probabilistic hypotheses are for the scalar draw and each active flag. -/
structure Laws (L : Label M g) : Prop where
  aux : IsFiniteMeasure L.π₀
  flag : ∀ i, IsFiniteMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))

def Holds (M : PM) (g R : ℝ) : Prop :=
  ∀ a, IsFiniteMeasure (M.trLaw a R (M.nT g R))

def edit (L : Label M g) (m : L.Θ₀ → ML M) : Label M g :=
  {L with marks := m}

def SameLab (L K : Label M g) : Prop :=
  Laws L ∧ ∃ m : L.Θ₀ → ML M, m =ᵐ[L.π₀] L.marks ∧
    (∀ θ, Physical M (L.marks θ) (m θ)) ∧ K = edit L m

def patch (F : Fam M g) (m : ∀ a, (F.lab a).Θ₀ → ML M) : Fam M g :=
  {F with lab := fun a => edit (F.lab a) (m a)}

def SameFam (F H : Fam M g) : Prop :=
  ∃ m : ∀ a, (F.lab a).Θ₀ → ML M,
    (∀ a, Laws (F.lab a)) ∧ (∀ a, m a =ᵐ[(F.lab a).π₀] (F.lab a).marks) ∧
    (∀ a θ, Physical M ((F.lab a).marks θ) (m a θ)) ∧ H = patch F m

theorem tag {ι : Type} [Countable ι] {A B : ι → Label M g}
    (h : ∀ a, SameLab (A a) (B a)) :
    SameFam (M:=M) (g:=g) ⟨ι,A⟩ ⟨ι,B⟩ := by
  choose m hm hp hB using fun a => (h a).2
  exact ⟨m,fun a => (h a).1,hm,hp,congrArg (fun w => Fam.mk ι w) (funext hB)⟩

theorem SameLab.refl (h : Laws L) : SameLab L L :=
  ⟨h,L.marks,Filter.EventuallyEq.rfl,fun _ => Physical.refl _ _,rfl⟩

theorem Laws.full (h : Laws L) : IsFiniteMeasure L.π := by
  haveI := h.aux
  haveI := h.flag
  unfold Label.π
  infer_instance

theorem extend {m : L.Θ₀ → ML M}
    (hm : m =ᵐ[L.π₀] L.marks) : ∀ᵐ θ ∂L.π, m θ.1 = L.marks θ.1 := by
  exact Measure.quasiMeasurePreserving_fst.ae hm

theorem SameLab.shape (h : SameLab L K) : L.S = K.S ∧ L.m = K.m ∧ L.A = K.A := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

theorem SameLab.geo (h : SameLab L K) (R : ℝ) (W : ℕ) :
    tS R W L = tS R W K ∧ L.anchor = K.anchor := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩
end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.extend
