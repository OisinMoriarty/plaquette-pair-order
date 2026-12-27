/-
At zero field the cost in the law cancels the scale of the coefficient
before a ratio is formed. Silent labels have vanishing ratio everywhere.
-/
import FH.Axis_Pot
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}

theorem product {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (r : ℝ) (A : Set α) :
    (ENNReal.ofReal r • μ.restrict A).prod ν =
      ENNReal.ofReal r • (μ.prod ν).restrict (A ×ˢ Set.univ) := by
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  haveI : IsFiniteMeasure (ENNReal.ofReal r • μ.restrict A) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  ext B hB
  rw [Measure.smul_apply,Measure.prod_apply hB,Measure.prod_apply hB,lintegral_smul_measure]

theorem crop_pi (hl : Law L) (A : Set L.Θ₀) (r a : ℝ) :
    (crop L A r a).π = ENNReal.ofReal r • L.π.restrict (A ×ˢ Set.univ) := by
  haveI := hl.1
  haveI := hl.2
  exact product L.π₀ (Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) r A

theorem normalize {α : Type} [MeasurableSpace α] (μ : Measure α) (r : ℝ) (hr : 0 < r)
    (A : Set α) (_hA : MeasurableSet A) (f : α → ℂ) (hf : ∀ x, x ∉ A → f x = 0) :
    (∫ x, f x / (r : ℂ) ∂(ENNReal.ofReal r • μ.restrict A)) = ∫ x, f x ∂μ := by
  rw [integral_smul_measure,ENNReal.toReal_ofReal hr.le,integral_div,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf,Complex.real_smul]
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem Silent.numerator (h : Silent L) (U : Pot M) (y : Fld)
    {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) : Nint U L y q i e = 0 := by
  unfold Nint
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.full] with θ he
  simp [he]

theorem Silent.parts (h : Silent L) (U : Pot M) (y : Fld)
    {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) :
    GAi U L y q i ω G = 0 := by
  simp [GAi,h.numerator]

theorem Silent.term (h : Silent L) (U : Pot M) (R : ℝ) (y : Fld) (ω : M.Hist)
    (G : ML M) : GA U L R y ω G = 0 := by
  simp [GA,excl,h.parts]

def White (M : PM) : Prop := ∀ Q ω, M.wi Q 0 ω = 1

theorem Energy.den (u : Energy U V) (hw : White M) (y : Fld) (Q : M.Cb) (e : M.Ext) :
    Dint (g:=g) U 0 Q e = Dint (g:=g) V y Q e := by
  unfold Dint
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [hw,u.on _ _ _ y]
  rfl
theorem Match.num (h : Match L K) (hl : Law L) (hw : White M) (u : Energy U V)
    (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) :
    Nint U L 0 q i e = Nint V K y q i e := by
  obtain ⟨A,r,a,hA,hr,hm,rfl⟩ := h
  unfold Nint
  rw [crop_pi hl]
  symm
  refine Eq.trans ?_ (normalize L.π r hr (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ) _ ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun θ => ?_
    dsimp only
    rw [← integral_div]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    dsimp only [crop]
    rw [hw,u.on _ _ _ y]
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    rfl
  · intro θ hθ
    have ho : θ.1 ∉ A := fun he => hθ ⟨he,Set.mem_univ _⟩
    simp [hm θ.1 ho]

theorem Match.parts (h : Match L K) (hl : Law L) (hw : White M) (u : Energy U V)
    (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) :
    GAi U L 0 q i ω G = GAi V K y q i ω G := by
  simp only [GAi,h.num hl hw u y,u.den (g:=g) hw y]
  rfl

theorem Match.term (h : Match L K) (hl : Law L) (hw : White M) (u : Energy U V)
    (R : ℝ) (y : Fld) (ω : M.Hist) (G : ML M) :
    GA U L R 0 ω G = GA V K R y ω G := by
  have he := h.parts hl hw u y (n:=M.nT g R)
  obtain ⟨A,r,a,hA,hr,hm,rfl⟩ := h
  unfold GA
  simp_rw [he]
  rfl
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Match.term
#print axioms FH.RiskH.Axis.Silent.term
