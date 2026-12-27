/-
The three descendants of an eligible index. An active flag has the
same trial law on both sides. The change of measure is only on the
auxiliary draw.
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

theorem Silent.failed (h : Silent L) (R : ℝ) (W : ℕ) : Silent (FH.C.failed R W L) := by
  unfold Silent
  dsimp only [C.failed]
  filter_upwards [h.full] with θ ht
  intro ω G s y
  rw [ht,zero_mul]

theorem Silent.real (h : Silent L) (U : Pot M) (F : Fam M g) (R : ℝ)
    (W j : ℕ) (δ : ℝ) : Silent (trueRes U F R W j δ L) := by
  unfold Silent
  dsimp only [trueRes]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with θ ht
  intro ω G s y
  rw [ht,zero_mul]

theorem Silent.dummy (h : Silent L) (U : Pot M) (F : Fam M g) (R : ℝ)
    (W j : ℕ) (c₀ δ : ℝ) : Silent (dumRes U F R W j c₀ δ L) :=
  ae_of_all _ fun _ _ _ _ _ => by simp [dumRes,excl,h.parts]

theorem Match.failed (h : Match L K) (hl : Law L) (R : ℝ) (W : ℕ) :
    Match (FH.C.failed R W L) (FH.C.failed R W K) := by
  obtain ⟨A,r,a,hA,hr,hm,rfl⟩ := h
  refine ⟨A ×ˢ Set.univ,r,a,hA.prod MeasurableSet.univ,hr,?_,?_⟩
  · intro θ hθ ω G s
    have ho : θ.1 ∉ A := fun he => hθ ⟨he,Set.mem_univ _⟩
    dsimp only [C.failed]
    rw [hm θ.1 ho,zero_mul]
  · have hp := crop_pi hl A r a
    unfold C.failed
    rw [hp]
    dsimp only [crop]
    congr 1
    funext ω G θ s y
    dsimp only
    rw [div_mul_eq_mul_div]
    rfl

theorem Match.real (h : Match L K) (f : Family F H) (m : Mass F) (u : Energy U V)
    (hw : White M) (t : Fresh M g R) (hl : Law L) (W j : ℕ) (δ : ℝ) :
    Match (trueRes U F R W j δ L) (trueRes V H R W j δ K) := by
  obtain ⟨A,r,a,hA,hr,hm,rfl⟩ := h
  refine ⟨A ×ˢ Set.univ,r,a * δ,hA.prod MeasurableSet.univ,hr,?_,?_⟩
  · intro θ hθ ω G s
    have ho : θ.1 ∉ A := fun he => hθ ⟨he,Set.mem_univ _⟩
    dsimp only [trueRes]
    rw [hm θ.1 ho,zero_mul]
  · haveI := hl.1
    haveI := t L.anchor
    have hp := product L.π₀ (M.trLaw L.anchor R (M.nT g R)) r A
    dsimp only [crop,trueRes]
    congr 1
    funext ω G θ s y
    dsimp only
    simp_rw [residual f m u hw R W j _ ω G y]
    rw [div_mul_eq_mul_div]
    rfl

theorem Match.dummy (h : Match L K) (f : Family F H) (m : Mass F) (u : Energy U V)
    (hw : White M) (hl : Law L) (R : ℝ) (W j : ℕ) (c₀ δ : ℝ) :
    Match (dumRes U F R W j c₀ δ L) (dumRes V H R W j c₀ δ K) := by
  have he := fun y => h.parts hl hw u y (n:=M.nT g R)
  refine ⟨Set.univ,1,dA R c₀ K * δ,MeasurableSet.univ,one_pos,?_,?_⟩
  · exact fun θ ht => (ht (Set.mem_univ θ)).elim
  · dsimp only [crop,dumRes]
    rw [ENNReal.ofReal_one,Measure.restrict_univ,one_smul,h.shape.2.2,h.shape.2.1]
    congr 1
    funext ω G θ s y
    dsimp only
    simp_rw [residual f m u hw R W j _ ω G y,he y]
    rw [Complex.ofReal_one,div_one]
    unfold excl
    rw [h.shape.2.2]
    rfl
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Match.failed
#print axioms FH.RiskH.Axis.Match.real
#print axioms FH.RiskH.Axis.Match.dummy
