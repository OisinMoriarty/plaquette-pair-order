/-
  The laminate correction has zero weak normal trace. Its affine cost
  integrates to zero, leaving only the mass of exceptional cubes.
-/
import FH.SH_VOffer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {p : Cu}

theorem dy_subzero (h : vd p) : dyCube p ⊆ dyCube K.q0 := by
  intro x hx
  exact K.mem_q0.2 fun i => ⟨(K.mem_dy'.1 hx i).1, K.dy_lt1 h hx i⟩

theorem int_support {f : V → ℝ} (h : vd p) (hs : ∀ x ∉ dyCube p, f x = 0) :
    ∫ x in Q, f x = ∫ x, f x := by
  rw [← FHE.cube_eq, ← setIntegral_congr_set K.cube_ae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hs x (fun hx' => hx (dy_subzero h hx')))

theorem Stage.sq (s : Stage p) : L2v Q s.Z := by
  obtain ⟨R,h⟩ := s.ub
  exact FHE.Bdd.L2 ⟨s.mz,Real.sqrt (3 * R^2),fun x => Real.sqrt_le_sqrt (vcoord (h x))⟩

theorem Stage.weak (s : Stage p) (h : vd p) : WeakZero s.Z := by
  intro f hf
  unfold ip
  rw [int_support h (f := fun x => FHE.dot (s.Z x) (grad f x)) (fun x hx => by
    simp [s.supp x hx,FHE.dot])]
  exact (s.wz f hf).2

theorem Stage.affine (s : Stage p) :
    Integrable (fun x => FHE.dot (s.Z x) s.b) ∧ ∫ x, FHE.dot (s.Z x) s.b = 0 := by
  have h := s.wz (dotL s.b) (dotL s.b).contDiff
  have e : ∀ x i, fderiv ℝ (dotL s.b) x (E3 i) = s.b i := fun x i =>
    (gradAt_of ((dotL s.b).hasFDerivAt (x := x))).2 i
  simp only [e] at h
  exact h

theorem Stage.int (s : Stage p) (h : vd p) (L : ℝ) : IntegrableOn (s.extra L) Q ∧
    ∫ x in Q, s.extra L x = L * ∑ a ∈ s.E, K.cs 1 a.1 := by
  have i1 := s.affine.1
  have i2 := (hit_int s.E).1.const_mul L
  refine ⟨(i1.add i2).integrableOn,?_⟩
  rw [int_support h (fun _ => s.out L)]
  unfold Stage.extra
  rw [integral_add i1 i2,integral_const_mul,s.affine.2,(hit_int s.E).2,zero_add]

#print axioms Stage.weak
#print axioms Stage.affine
#print axioms Stage.int
end FH.QG.SH.VF
