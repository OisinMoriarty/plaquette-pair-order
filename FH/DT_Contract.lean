/-
Expand a patch sum into the multiplicities at each grid point. This identifies the dual scalar field for all the prism probes.
-/
import FH.DT_RowProbe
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

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

theorem hits_sum (x : ZMod M) (r : ℕ) (F : ZMod M → ℝ) :
    ∑ w, (hits x w r:ℝ) * F w = ∑ j ∈ Finset.range r, F (x + j) := by
  have u : ∀ j ∈ Finset.range r, (fun j : ℕ => x + j) j ∈ (Finset.univ : Finset (ZMod M)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to u]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g:=fun _ => F w) (fun j hj => congrArg F (Finset.mem_filter.1 hj).2),
    Finset.sum_const,nsmul_eq_mul]
  rfl

theorem block_sum (q : Prism i) (z : Grid m L) (F : Grid m L → ℝ) :
    block m L q F z =
      ∑ x ∈ Finset.range (widthX q), ∑ y ∈ Finset.range (widthY q),
      ∑ k ∈ Finset.range (widthT q), F ((z.1.1+x,z.1.2+y),z.2+k) := by
  rcases z with ⟨⟨x,y⟩,k⟩
  simp [block,Mesh.patchSum,Mesh.band,Mesh.shift,d,Net.dir,vert,Prod.smul_mk,Prod.mk_add_mk,
    widthX,widthY,widthT]

theorem hits_block (q : Prism i) (z : Grid m L) (F : Grid m L → ℝ) :
    ∑ g, (mult q z g:ℝ) * F g = block m L q F z := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,block_sum]
  simp only [mult,Nat.cast_mul,mul_assoc,← Finset.mul_sum]
  rw [hits_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hits_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hits_sum]

theorem contract (q : Prism i) (c : Colors i) (α : boxRoots m L i c → ℝ) (F : Grid m L → ℝ) :
    ∑ z, α z * block m L q F z.1 = ∑ g, coeff q c α g * F g := by
  simp_rw [← hits_block,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [coeff,Finset.sum_mul,mul_assoc]

theorem lawX_sum (P : Params) (t : ℝ) (q : Prism i) (c : Colors i)
    (α : boxRoots m L i c → ℝ) (h : THist) :
    lawX P t q c α h = ∑ g, coeff q c α g *
      volumeDir P m L t q.1.1.1 q.1.2.1 h g :=
  contract q c α _

end Oct
end FH.DT
#print axioms FH.DT.Oct.lawX_sum

