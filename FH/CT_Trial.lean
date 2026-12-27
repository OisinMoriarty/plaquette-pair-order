import FH.CT_Climb
import FH.SY_LawAll
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6 FH.SY FH.CN
namespace Trial
variable {R : ℝ} (h₃ : 3000 ≤ R) (h : 200*R ≤ min (d:ℝ) J)


def perm (γ : BoxSym) : Cv8 ≃ᵐ Cv8 :=
  ⟨γ.convention,measurable_of_finite _,measurable_of_finite _⟩

include h₃ h

lemma subprob (p : FHG.V3) (c : Cv8) : IsProbabilityMeasure (lwC d J p R c) :=
  (R6.lawC c p h₃ h).1

lemma sub_me : ME (Subtype.val : CbB d J → Box) := by
  obtain ⟨c⟩ := (inferInstance : Nonempty Cv8)
  haveI := subprob h₃ h 0 c
  obtain ⟨x,_⟩ := Filter.Eventually.exists (Filter.Eventually.of_forall
    (f:=ae (lwC d J 0 R c)) fun _ => True.intro)
  exact subME cb_meas ⟨x,x.2⟩

lemma sub_map (p : FHG.V3) (c : Cv8) : (lwC d J p R c).map Subtype.val = lawT c p R := by
  unfold lwC
  refine (map_comap_subtype_coe (cb_meas (d:=d) (J:=J)) (lawT c p R)).trans ?_
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [lawT_ae c p (show 0 < R by linarith)] with Q hQ
  exact hQ.cube (by linarith) h h₃

lemma trans_map (γ : BoxSym) (p : FHG.V3) (c : Cv8) :
    (lwC d J p R c).map (fun Q => γ.box Q.1) =
      lawT (perm γ c) (γ.centre p) R := by
  rw [show (fun Q : CbB d J => γ.box Q.1) = γ.box ∘ Subtype.val from rfl,
    ← Measure.map_map γ.box.measurable measurable_subtype_coe,sub_map h₃ h]
  exact γ.law c p R

end Trial
#print axioms Trial.trans_map
end FH.CT
