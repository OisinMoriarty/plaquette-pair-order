/-
Composition of the existing trial laws on the lifted boxes. Each
reflection is followed by the integer translation dictated by the
two canonical charts.
-/
import FH.P84S_Cubes
import FH.SY_Cov
open FH.PA FH.PB FH.R6 MeasureTheory
noncomputable section
namespace FH.P84S

def afterBox (a b : FH.SY.BoxSym) : FH.SY.BoxSym where
  box := a.box.trans b.box
  centre p := b.centre (a.centre p)
  convention := a.convention.trans b.convention
  ok h := b.ok (a.ok h)
  ok_inv h := a.ok_inv (b.ok_inv h)
  law c p R := by
    change (lawT c p R).map (b.box ∘ a.box) =
      lawT (b.convention (a.convention c)) (b.centre (a.centre p)) R
    rw [← Measure.map_map b.box.measurable a.box.measurable,a.law,b.law]

def Motion.Lawful (m : Motion) : Prop :=
  ∃ γ : FH.SY.BoxSym, (∀ p, γ.centre p = m.vec p) ∧ ∀ Q, γ.box Q = m.box Q

theorem off_zero (o : ℤ) : FH.SY.offT 0 o = o := by
  unfold FH.SY.offT
  omega

namespace Dir
open FH.SY (reverseT reflectY reflectX translate shiftBox rvB xBox yBox)
variable (r : Dir)
theorem lawful (a : Site) (j : ℤ) : (r.motion a j).Lawful := by
  rcases r with _ | (_|_)
  · refine ⟨afterBox reverseT (translate (0,0) j),?_,?_⟩
    · intro p
      change (p.1+(0:ℤ),p.2.1+(0:ℤ),-p.2.2+j) = _
      simp [motion,Motion.vec,Sign.real]
      ring
    · intro Q
      change shiftBox (0,0) j (rvB Q) = _
      simp only [shiftBox,rvB,motion,Motion.box,Motion.phase,Sign.start,Sign.lower,
        Sign.axisPhase,Sign.flip,Sign.rev,off_zero,add_zero,Bool.false_eq_true,if_false,if_true]
      rw [show -Q.t0-Q.len+(j:ℝ) = j-Q.t0-Q.len by ring]
  · refine ⟨afterBox reflectY (translate (0,a.2) 0),?_,?_⟩
    · intro p
      change (p.1+(0:ℤ),-p.2.1+a.2,p.2.2+0) = _
      simp [motion,Motion.vec,Sign.real]
      ring
    · intro Q
      change shiftBox (0,a.2) 0 (yBox Q) = _
      simp only [shiftBox,yBox,motion,Motion.box,Motion.phase,Sign.start,Sign.lower,
        Sign.axisPhase,Sign.flip,Sign.rev,off_zero,add_zero,Bool.false_eq_true,if_false,if_true]
      rw [show 1-Q.x2-(Q.L2:ℤ)+a.2 = a.2+1-Q.x2-Q.L2 by ring]
  · refine ⟨afterBox reflectX (translate (a.1,0) 0),?_,?_⟩
    · intro p
      change (-p.1+a.1,p.2.1+(0:ℤ),p.2.2+0) = _
      simp [motion,Motion.vec,Sign.real]
      ring
    · intro Q
      change shiftBox (a.1,0) 0 (xBox Q) = _
      simp only [shiftBox,xBox,motion,Motion.box,Motion.phase,Sign.start,Sign.lower,
        Sign.axisPhase,Sign.flip,Sign.rev,off_zero,add_zero,Bool.false_eq_true,if_false,if_true]
      rw [show 1-Q.x1-(Q.L1:ℤ)+a.1 = a.1+1-Q.x1-Q.L1 by ring]

theorem centred_lawful (d J : ℕ) (X : Finset Cell) : (r.centred d J X).Lawful :=
  r.lawful _ _
end Dir

/-- The trial-list part of SY.tmap only needs the single-cube law.
The change of histories is allowed to depend on the trial. -/
theorem map_trials {M : C.PM} {a a' : M.Pt} {R : ℝ} (k : ℕ)
    (φ : M.Cb ≃ᵐ M.Cb) (E : Equiv.Perm M.Conv) (hE : Measurable E) (hE' : Measurable E.symm)
    (e : ∀ c, (M.law c a R).map φ = M.law (E c) a' R)
    [∀ c, IsFiniteMeasure (M.law c a R)] [∀ c, IsFiniteMeasure (M.law c a' R)] :
    (M.trLaw a R k).map (FH.SY.trE (M:=M) φ E hE hE' k) = M.trLaw a' R k := by
  let T := FH.SY.trE (M:=M) φ E hE hE' k
  have mc : ∀ c : M.Conv, Measurable fun Q : Fin k → M.Cb => ((c,Q) : C.Tr M k) :=
    fun c => measurable_prodMk_left
  have pp : ∀ c, (Measure.pi fun _ : Fin k => M.law c a R).map (fun Q i => φ (Q i)) =
      Measure.pi fun _ : Fin k => M.law (E c) a' R := fun c =>
    (measurePreserving_pi (fun _ : Fin k => M.law c a R) (fun _ : Fin k => M.law (E c) a' R)
      (f:=fun _ => φ) fun _ => ⟨φ.measurable,e c⟩).map_eq
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply T.measurable hs]
  unfold C.PM.trLaw
  rw [Measure.smul_apply,Measure.smul_apply,Measure.finset_sum_apply,Measure.finset_sum_apply]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun c _ => ?_
  have mp : Measurable fun (Q : Fin k → M.Cb) i => φ (Q i) :=
    measurable_pi_lambda _ fun i => φ.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply (mc _) hs,Measure.map_apply (mc _) (T.measurable hs),
    ← pp c,Measure.map_apply mp (mc _ hs)]
  rfl

end FH.P84S
#print axioms FH.P84S.Dir.centred_lawful
#print axioms FH.P84S.map_trials
