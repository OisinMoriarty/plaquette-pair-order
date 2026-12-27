import FH.CT_Trial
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


include h₃ h

abbrev lists (d J : ℕ) [NeZero d] [NeZero J] (p : FHG.V3) (R : ℝ) (n : ℕ) :=
  Mix.law n (lwC d J p R)

lemma all_tb (p : FHG.V3) (n : ℕ) :
    ∀ᵐ q ∂lists d J p R n, ∀ i, Tb p R (q.2 i).1 := by
  haveI : ∀ c, IsProbabilityMeasure (lwC d J p R c) := subprob h₃ h p
  exact Mix.each n (lwC d J p R) (P:=fun Q => Tb p R Q.1)
    (measurable_subtype_coe (tb_meas p R)) (fun c => (R6.lawC c p h₃ h).2)

theorem transported (h' : 200*R ≤ min (e:ℝ) K) (γ : BoxSym) (p : FHG.V3) (n : ℕ) :
    IsProbabilityMeasure (lists d J p R n) ∧
    TrC (lists d J p R n) (lists e K (γ.centre p) R n)
      (fun q q' => ∀ i, Tb p R (q.2 i).1 ∧ (q'.2 i).1 = γ.box (q.2 i).1) := by
  haveI : ∀ c, IsProbabilityMeasure (lwC d J p R c) := subprob h₃ h p
  haveI : ∀ c, IsProbabilityMeasure (lwC e K (γ.centre p) R c) :=
    subprob h₃ h' (γ.centre p)
  haveI : IsProbabilityMeasure (lists d J p R n) := Mix.prob _ _
  have m := (ME.equiv γ.box).comp (sub_me h₃ h)
  let r := MeasurableEquiv.refl Cv8
  let ν := fun c => lawT c (γ.centre p) R
  refine ⟨inferInstance,pull (Mix.climb_me n (perm γ) m)
    (Mix.climb_me n r (sub_me h₃ h')) ?_ ?_⟩
  · exact (Mix.climb_map n (lwC d J p R) (perm γ) m ν (trans_map h₃ h γ p)).trans
      (Mix.climb_map n (lwC e K (γ.centre p) R) r (sub_me h₃ h') ν
        (sub_map h₃ h' (γ.centre p))).symm
  · exact (all_tb h₃ h p n).mono fun _ g _ eq i =>
      ⟨g i,(congrArg (fun x : Cv8 × (Fin n → Box) => x.2 i) eq).symm⟩

end Trial
#print axioms Trial.transported
end FH.CT
