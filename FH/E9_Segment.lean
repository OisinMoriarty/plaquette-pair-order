/-
FH.E9_Segment. Line integration and a squared difference bound.
-/
import FH.E9_Move
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}

abbrev unitI := Set.Icc (0:ℝ) 1

theorem mk_dot (D : V →L[ℝ] ℝ) (v : V) :
    D v = dot (fun i => D (Pi.single i 1)) v := by
  have e : (∑ i, v i • (Pi.single i 1 : V)) = v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne (Ne.symm ne)]
    · simp
  calc
    D v = D (∑ i, v i • (Pi.single i 1 : V)) := congrArg D e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,dot,mul_comm (v _)]

theorem along (hf : Smooth f) (x v : V) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (dot (grad f (x+t • v)) v) t := by
  have e : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have z := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t e)
  rw [mk_dot] at z
  exact z

theorem dot_c {X : Type*} [TopologicalSpace X] {a b : X → V}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun t => dot (a t) (b t) := by
  unfold dot; fun_prop

theorem along_int (hf : Smooth f) (x v : V) :
    (∫ t in unitI, dot (grad f (x+t • v)) v) = f (x+v) - f x := by
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => along hf x v t) ((dot_c ((grad_cont' hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))) continuous_const).intervalIntegrable _ _)
  simpa only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    one_smul,zero_smul,add_zero,unitI] using z

theorem unit_jensen {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in unitI, g t)^2 ≤ ∫ t in unitI, g t ^2 := by
  have m := mean_sq (ν:=volume) (L:=unitI) isCompact_Icc measurableSet_Icc
    (by simp [unitI]) hg (∫ t in unitI, g t)
  have b := integral_nonneg (μ:=volume.restrict unitI)
    (fun t => sq_nonneg (g t - ∫ r in unitI, g r))
  rw [m] at b
  linarith only [b]

theorem dot_sq (x y : V) : dot x y ^ 2 ≤ sq x * sq y :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem along_sq (hf : Smooth f) (x v : V) :
    (f (x+v) - f x)^2 ≤ sq v * (∫ t in unitI, sq (grad f (x+t • v))) := by
  have a : Continuous (fun t : ℝ => grad f (x+t • v)) :=
    (grad_cont' hf).comp (continuous_const.add (continuous_id.smul continuous_const))
  have b : Continuous fun t : ℝ => dot (grad f (x+t • v)) v := dot_c a continuous_const
  rw [← along_int hf,←integral_const_mul]
  refine (unit_jensen b).trans ?_
  exact integral_mono (b.pow 2).integrableOn_Icc
    (continuous_const.mul (sq_cont.comp a)).integrableOn_Icc
    fun t => (dot_sq _ _).trans_eq (mul_comm _ _)

#print axioms along_sq
end FHE.Interior
