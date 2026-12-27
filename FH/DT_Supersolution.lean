/-
An order bound for finite positive evolution. This comparison controls the short-time kernel starting from either checkerboard.
-/
import FH.DT_Columns
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Probe
open Classical FH.F4 FH.BR
variable {X ι : Type} [Fintype X] [DecidableEq X]
variable {v : X → ℝ} {I : Finset ι} {k : ι → ℝ} {m : ι → X → Option X}
variable {r s t T : ℝ}

def envelope (a : X → ℝ) (t : ℝ) : Eu X := WithLp.toLp 2 fun x => Real.exp (a x * t)
def tangent (a : X → ℝ) (t : ℝ) : Eu X := WithLp.toLp 2 fun x => Real.exp (a x * t) * a x

theorem diff (a : X → ℝ) (t : ℝ) : HasDerivAt (envelope a) (tangent a t) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ)
  have h : HasDerivAt (fun t : ℝ => fun x => Real.exp (a x * t))
      (fun x => Real.exp (a x * t) * a x) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    simpa using ((hasDerivAt_id' t).const_mul (a i)).exp
  exact e.symm.hasFDerivAt.comp_hasDerivAt t h

def Upper (v : X → ℝ) (I : Finset ι) (k : ι → ℝ) (m : ι → X → Option X)
    (a : X → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x, gn v I k m (envelope a t) x ≤ tangent a t x

theorem evolve {a : X → ℝ} (M : Eu X →L[ℝ] Eu X) (x : X) (s t : ℝ) :
    HasDerivAt (fun t => sg M (s-t) (envelope a t) x)
      (sg M (s-t) (tangent a t - M (envelope a t)) x) t := by
  have h : HasDerivAt (fun t : ℝ => sg M (s-t)) (-(sg M (s-t) * M)) t := by
    have d : HasDerivAt (fun t : ℝ => s-t) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub s
    have := HasDerivAt.scomp (h:=fun t => s-t) t (hasDerivAt_exp_smul_const M (s-t)) d
    rw [neg_one_smul] at this
    exact this
  have r := h.clm_apply (diff a t)
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, neg_add_eq_sub, ← map_sub] at r
  exact (cd x).hasFDerivAt.comp_hasDerivAt t r

theorem transport {a : X → ℝ} (hk : ∀ e ∈ I, 0 ≤ k e) (h : Upper v I k m a T)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ T)
    (f : Eu X) (hf : ∀ x, f x ≤ envelope a r x) (x : X) :
    sg (gn v I k m) (s-r) f x ≤ envelope a s x := by
  let M := gn v I k m
  let F : ℝ → ℝ := fun t => sg M (s-t) (envelope a t) x
  have d := evolve (a:=a) M x s
  have u : F r ≤ F s := by
    refine (monotoneOn_of_deriv_nonneg (convex_Icc r s)
      (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_)
      (Set.left_mem_Icc.2 hrs) (Set.right_mem_Icc.2 hrs) hrs
    rw [interior_Icc] at ht
    rw [(d t).deriv]
    exact sg_nn hk (sub_nonneg.2 ht.2.le) _
      (fun y => sub_nonneg.2 (h t ⟨hr.trans ht.1.le,ht.2.le.trans hs⟩ y)) x
  unfold F at u
  rw [sub_self,sg_zero,ContinuousLinearMap.one_apply] at u
  have b := sg_nn (v:=v) (m:=m) hk (sub_nonneg.2 hrs) (envelope a r - f)
    (fun y => sub_nonneg.2 (hf y)) x
  rw [map_sub] at b
  exact (sub_nonneg.1 b).trans u

end Probe
end FH.DT
#print axioms FH.DT.Probe.transport

