/-
Pressure is bounded below by the two-site trial-state energy at zero field. A single oriented hopping term suffices.
-/
import FH.DT_ProbeNorm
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
open Classical FH.F4 FH.HX FH.HX.Pm FHG Matrix

def edge (S : Shape) (x y : S.V) : Matrix (Cf S) (Cf S) ℝ :=
  (lowr S x)ᵀ * lowr S y + (lowr S y)ᵀ * lowr S x

def kinetic (S : Shape) : Matrix (Cf S) (Cf S) ℝ :=
  ∑ h : Bool, edgeSum S (edge S) h

theorem bond_nn (S : Shape) (x y : S.V) (f g : Cf S) :
    0 ≤ ((lowr S x)ᵀ * lowr S y) f g := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun z _ => ?_
  simp only [Matrix.transpose_apply,lowr]
  split_ifs <;> norm_num

theorem term_nn (S : Shape) (x : S.V) (h : Bool) (f g : Cf S) :
    0 ≤ (match S.nb x h with | some y => edge S x y | none => 0) f g := by
  cases S.nb x h with
  | none => exact le_rfl
  | some y => exact add_nonneg (bond_nn S x y f g) (bond_nn S y x f g)

theorem kinetic_nn (S : Shape) (f g : Cf S) : 0 ≤ kinetic S f g := by
  simp only [kinetic,edgeSum,Matrix.sum_apply]
  exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun x _ => term_nn S x h f g

theorem witness : ∃ f g, 1 ≤ kinetic (oS 2 1) f g := by
  let S := oS 2 1
  let x : S.V := (⟨0,by decide⟩,⟨0,by decide⟩)
  let y : S.V := (⟨1,by decide⟩,⟨0,by decide⟩)
  let f : Cf S := fun z => decide (z = x)
  let g : Cf S := fun z => decide (z = y)
  let q : Cf S := fun _ => false
  have u (z : S.V) : Function.update (fun w => decide (w = z)) z false = q := by
    funext w
    by_cases t : w = z
    · subst w; rw [Function.update_self]
    · simp [t,q]
  have v : 1 ≤ ((lowr S x)ᵀ * lowr S y) f g := by
    rw [Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (a:=q) (fun z _ => ?_) (Finset.mem_univ _))
    · simp [lowr,f,g,u]
    · simp only [Matrix.transpose_apply,lowr]
      split_ifs <;> norm_num
  have h : S.nb x true = some y := by rfl
  refine ⟨f,g,?_⟩
  simp only [kinetic,edgeSum,Matrix.sum_apply]
  refine le_trans ?_ (Finset.single_le_sum (a:=true)
    (fun h _ => Finset.sum_nonneg fun z _ => term_nn S z h f g) (Finset.mem_univ _))
  refine le_trans ?_ (Finset.single_le_sum (a:=x)
    (fun z _ => term_nn S z true f g) (Finset.mem_univ _))
  change 1 ≤ (match S.nb x true with | some z => edge S x z | none => 0) f g
  rw [h]
  exact v.trans (le_add_of_nonneg_right (bond_nn S y x f g))

theorem energy : minE (Hr (oS 2 1)) ≤ -(1/8) := by
  let S := oS 2 1
  let f : Cf S → ℝ := fun _ => 1/2
  have n : Fintype.card (Cf S) = 4 := by
    simp [Cf,Shape.V,S,oS]
  have k : f ⬝ᵥ f = 1 := by
    simp [dotProduct,f,n]
    norm_num
  have w : 1 ≤ ∑ x, ∑ y, kinetic S x y := by
    obtain ⟨x,y,h⟩ := witness
    exact h.trans ((Finset.single_le_sum (f:=kinetic S x)
      (fun _ _ => kinetic_nn _ _ _) (Finset.mem_univ y)).trans
        (Finset.single_le_sum (f:=fun x => ∑ y, kinetic S x y)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => kinetic_nn _ _ _)) (Finset.mem_univ x)))
  refine le_trans (csInf_le (minE_bdd (Hr_T S)) ⟨f,k,rfl⟩) ?_
  have b : Hr S = -(1/2:ℝ) • kinetic S := rfl
  change FHG.qf (Hr S) f ≤ _
  rw [b]
  simp only [FHG.qf,dotProduct,mulVec,Matrix.smul_apply,smul_eq_mul,f,← Finset.mul_sum,← Finset.sum_mul]
  linarith

theorem pressure {P : Params} {cp : ℝ} (h : PTie P cp) :
    P.τ/8 ≤ P.p + cp*P.ε₀ := by
  have u := h 2 1 (by decide) (by decide)
  push_cast at u
  linarith [mul_le_mul_of_nonneg_left energy P.hτ.le]

end Probe
end FH.DT
#print axioms FH.DT.Probe.pressure

