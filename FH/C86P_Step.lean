/-
H.8(b), full one-step covariance induction. The full-measure auxiliary set
is propagated through all five kinds, including the mark-free dummies.
No full-measure auxiliary statement is upgraded to all samples.
-/
import FH.C86P_Layers

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube.Layers
open Classical

variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0} {F : C.Fam M 0}
  {S : Layers V E U F} {H : Law M V E} {R : ℝ} {W j : ℕ} (c₀ ε : ℝ)
  [Fintype V] [Fintype E] {src dst : E → V}

theorem unmarked {A : First V E} (h : Neutral src dst A) :
    Covariant src dst (defect src dst 0) A := by
  intro g s t hs hst ht
  rw [defect_zero, zero_mul]
  exact (neutral_iff.mp h) g s t hs hst ht

theorem Good.extra (h : S.Good src dst) (b : S.Side H R W j src dst) :
    (S.extra H R W j).Good src dst :=
  fun a ω G => (b.ready a.1 a.2).gain_neutral h.1 (h.2 a.1) ω G

theorem Good.extend (h : S.Good src dst) (b : S.Side H R W j src dst) :
    (S.extend H R W j).Good src dst := by
  intro a ω G
  rcases a with a | a
  · exact h.1 a ω G
  · exact h.extra b a ω G

theorem Good.residual (h : S.Good src dst) (b : S.Side H R W j src dst)
    (Q : M.Cb) (ω : M.Hist) (G : ML M) :
    Neutral src dst (S.residual H R W j Q ω G) :=
  ((h.extra b).on (b.summable Q ω G)).residual

theorem Good.part (h : S.Good src dst) (b : S.Side H R W j src dst)
    (p : Particle F W) :
    (S.part H R W c₀ p).Valid src dst ∧ IsProbabilityMeasure (p.asLabel U F R W c₀).π₀ := by
  cases p with
  | inl a => exact ⟨h.2 a, b.prob a⟩
  | inr a =>
    exact ⟨Eventually.of_forall fun _ ω G _ =>
      unmarked ((b.ready a.1 a.2).gain_neutral h.1 (h.2 a.1) ω G).neg,
      inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))⟩

theorem mark_prod {ι : Type*} (I : Finset ι) (Z : ι → Kernels V E)
    (B : ι → First V E) (r : ℝ)
    (h : ∀ i ∈ I, Covariant src dst (defect src dst (Z i)) (B i)) :
    Covariant src dst (defect src dst (∑ i ∈ I, Z i)) (First.fixed r * ∏ i ∈ I, B i) := by
  have e := covariant_prod I B (fun i => defect src dst (Z i)) h
  refine ((neutral_fixed _ _ r).mul_covariant e).congr ?_
  intro g s t _ _ _
  simp only [Finset.sum_apply]
  exact (map_sum (defectL src dst g s t) Z I).symm

theorem Good.group (h : S.Good src dst) (b : S.Side H R W j src dst)
    (a : CIx F R W) : (S.group H R W c₀ a).Valid src dst := by
  let P : Fin a.1.1 → Label M 0 := fun i => (a.1.2 i).asLabel U F R W c₀
  have hp := fun i => h.part c₀ b (a.1.2 i)
  haveI : ∀ i, IsProbabilityMeasure (P i).π₀ := fun i => (hp i).2
  have he : ∀ᵐ θ ∂Measure.pi (fun i => (P i).π₀),
      ∀ i, (S.part H R W c₀ (a.1.2 i)).AtSample src dst (θ i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun i => (P i).π₀) i).ae (hp i).1
  unfold Coef.Valid
  filter_upwards [he] with θ ht
  intro ω G s
  exact mark_prod Finset.univ
    (fun i => (S.part H R W c₀ (a.1.2 i)).mark ω G (θ i) (fun k => s ⟨i,k⟩))
    (fun i => (S.part H R W c₀ (a.1.2 i)).val ω G (θ i) (fun k => s ⟨i,k⟩))
    (a.1.1.factorial : ℝ)⁻¹ fun i _ => ht i ω G (fun k => s ⟨i,k⟩)

theorem valid_fail (R : ℝ) (W : ℕ) {A : Coef V E L} (hA : A.Valid src dst) :
    (fail R W A).Valid src dst := by
  unfold Coef.Valid
  filter_upwards [hA.flags] with θ hθ
  intro ω G s
  exact (hθ ω G θ.2).mul_neutral (neutral_fixed _ _ (M.fail 0 (s ()) ω G))

theorem Good.realResidual (h : S.Good src dst) (b : S.Side H R W j src dst)
    {A : Coef V E L} (hA : A.Valid src dst) :
    (S.realResidual H R W j ε A).Valid src dst := by
  have he : ∀ᵐ θ ∂L.π₀.prod (M.trLaw L.anchor R (M.nT 0 R)),
      A.AtSample src dst θ.1 := Measure.quasiMeasurePreserving_fst.ae hA
  unfold Coef.Valid
  filter_upwards [he] with θ hθ
  intro ω G s
  apply (hθ ω G s).mul_neutral
  exact neutral_sum _ _ fun i _ => (neutral_fixed _ _ _).mul
    (h.residual b (θ.2.2 i) ω G)

theorem Good.dummyResidual (h : S.Good src dst) (b : S.Side H R W j src dst)
    {i : F.ι} (hi : Elig W (F.lab i)) :
    (S.dummyResidual H R W j c₀ ε (S.lab i)).Valid src dst := by
  unfold Coef.Valid
  filter_upwards [(b.ready i hi).ae] with q hq
  intro ω G _
  apply unmarked
  dsimp only [Layers.dummyResidual, exclude]
  split
  · exact covariant_zero _ _ _
  · rename_i hx
    apply Neutral.neg
    exact neutral_sum _ _ fun k _ =>
      (trial_neutral_ae h.1 (h.2 i) (hq ω G hx k)).mul (h.residual b (q.2 k) ω G)

theorem Good.step (h : S.Good src dst) (b : S.Side H R W j src dst) :
    (S.step H R W j c₀ ε).Good src dst := by
  refine ⟨h.extend b, ?_⟩
  intro a
  rcases a with a | a | ⟨k,a⟩
  · exact h.group c₀ b a
  · exact h.2 a.1
  · fin_cases k
    · exact valid_fail R W (h.2 a.1)
    · exact h.realResidual ε b (h.2 a.1)
    · exact h.dummyResidual c₀ ε b a.2

#print axioms unmarked
#print axioms Good.extra
#print axioms Good.extend
#print axioms Good.residual
#print axioms Good.part
#print axioms mark_prod
#print axioms Good.group
#print axioms valid_fail
#print axioms Good.realResidual
#print axioms Good.dummyResidual
#print axioms Good.step
end FH.C86P.Cube.Layers
