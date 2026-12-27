/-
The recursion needs a common full-measure set of old auxiliary samples,
not pointwise regularity of every trial list. Flags may vary freely.
Inputs to the guarded quotient are never required on excluded histories.
-/
import FH.C86P_Projection

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube
open Classical
variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0}
    {P : Old V E U} {A : Coef V E L} {H : Law M V E}
    [Fintype V] [Fintype E] {src dst : E → V} {R : ℝ} {n : ℕ}

def Coef.AtSample (src dst : E → V) (A : Coef V E L) (θ : L.Θ₀) : Prop :=
  ∀ ω G s, Covariant src dst (defect src dst (A.mark ω G θ s)) (A.val ω G θ s)

def Coef.Valid (src dst : E → V) (A : Coef V E L) : Prop :=
  ∀ᵐ θ ∂L.π₀, A.AtSample src dst θ

theorem Coef.Good.valid (h : A.Good src dst) : A.Valid src dst :=
  Eventually.of_forall fun θ ω G s => h ω G θ s

theorem Coef.Valid.flags (h : A.Valid src dst) :
    ∀ᵐ θ ∂L.π, A.AtSample src dst θ.1 := Measure.quasiMeasurePreserving_fst.ae h

theorem num_boundary_ae (hP : P.Good src dst) (hA : A.Valid src dst)
    {q : Tr M n} {i : Fin n} {e : M.Ext} (h : Inputs H P A src dst q i e) :
    Covariant src dst (H.wall (q.2 i) e) (nInt H P A q i e) := by
  refine covariant_mean h.nAux ?_
  filter_upwards [h.nIntg, h.nOld, h.nWall, hA.flags] with θ hi ho hw hθ
  refine covariant_mean hi ?_
  filter_upwards [ho, hw] with ω hs he
  have hh := ((ordinary_covariant H hP e hs).mul
      (hθ ω (L.marks θ.1) θ.2)).mul_neutral
      (neutral_fixed _ _ (prior q i ω (L.marks θ.1)))
  intro g s t h0 hst h1
  rw [show defect src dst (integrand H P A q i e θ ω).dir g s t = _
      from hh g s t h0 hst h1]
  change _ * (integrand H P A q i e θ ω).base = _
  by_cases hz : (integrand H P A q i e θ ω).base = 0
  · rw [hz, mul_zero, mul_zero]
  · have hm := he hz g s t h0 hst h1
    rw [defect_add] at hm
    simp only [Pi.add_apply, hm]

theorem trial_neutral_ae (hP : P.Good src dst) (hA : A.Valid src dst)
    {q : Tr M n} {i : Fin n} {ω : M.Hist} {G : ML M}
    (h : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      Inputs H P A src dst q i (M.ext (q.2 i) ω G)) :
    Neutral src dst (trial H P A q i ω G) := by
  refine neutral_guarded _ fun ha => ?_
  exact ⟨_, num_boundary_ae hP hA (h ha), den_boundary hP (h ha), (h ha).den⟩

/-- The same trial law is used for the dummy residual and for the gain.
The first statement applies only outside the exclusion guard. -/
structure Ready (H : Law M V E) (P : Old V E U) (A : Coef V E L)
    (src dst : E → V) (R : ℝ) : Prop where
  intg : ∀ ω G, ¬M.has (M.B L.anchor (4*R)) G →
    First.IntegrableAt (M.trLaw L.anchor R (M.nT 0 R))
      fun q => ∑ i, trial H P A q i ω G
  ae : ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ∀ ω G, ¬M.has (M.B L.anchor (4*R)) G →
    ∀ i, M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      Inputs H P A src dst q i (M.ext (q.2 i) ω G)

theorem Ready.gain_neutral (h : Ready H P A src dst R) (hP : P.Good src dst)
    (hA : A.Valid src dst) (ω : M.Hist) (G : ML M) : Neutral src dst (gain H P A R ω G) := by
  unfold gain exclude
  split
  · exact covariant_zero _ _ _
  · rename_i hx
    refine neutral_mean (h.intg ω G hx) ?_
    filter_upwards [h.ae] with q hq
    exact neutral_sum _ _ fun i _ => trial_neutral_ae hP hA (hq ω G hx i)

/-- The primitive input may be a signed product or zero. Its real
zeroth coefficient and its mark response suffice. -/
def primitive (L : Label M 0)
    (Z : M.Hist → ML M → L.Θ₀ → L.Smp → Kernels V E) : Coef V E L where
  val ω G θ s := First.weight (L.f ω G θ s 0).re (Z ω G θ s)
  mark := Z

theorem primitive_good (L : Label M 0)
    (Z : M.Hist → ML M → L.Θ₀ → L.Smp → Kernels V E) (src dst : E → V) :
    (primitive L Z).Good src dst :=
  fun _ _ _ _ => covariant_weight _ _ _ _

omit [Fintype V] [Fintype E] in
theorem primitive_agrees (L : Label M 0)
    (Z : M.Hist → ML M → L.Θ₀ → L.Smp → Kernels V E)
    (h : ∀ ω G θ s, (L.f ω G θ s 0).im = 0) : (primitive L Z).Agrees := by
  intro ω G θ s
  exact Complex.ext rfl (h ω G θ s).symm

#print axioms Coef.Good.valid
#print axioms Coef.Valid.flags
#print axioms num_boundary_ae
#print axioms trial_neutral_ae
#print axioms Ready.gain_neutral
#print axioms primitive_good
#print axioms primitive_agrees
end FH.C86P.Cube
