/-
The centered occupation field agrees on each nontrivial leaf. Unit fallback cubes need only the deterministic site bound, since |ν|≤6 and the field is uniformly bounded.
-/
import FH.DT_SurfaceInt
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

open FH.BR
theorem static_test (P : Params) (m : ℕ) (h : THist) {b : V3_D}
    (b0 : b 0 = 0) (b1 : b 1 = 0) (Q : Box) :
    test P m h b Q = b 2 * bulk Q (centerN P m h) := by
  have e : (fun y : Ev => mvE b y.2) = fun _ => 0 := by
    funext y
    cases y.2 <;> simp [mvE,b0,b1]
  rw [test,Partition.tilt,e,center_bulk]
  simp

theorem layer_piece (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (ho : q.1.1.1 = false) (hp : p ∈ tree m L j t q c)
    (ne : p.j ≠ 0) (P : Params) (h : THist) (α : boxRoots m L i c → ℝ) :
    bulk p.box (layer P t q c α h) = test P m h (tilt q c t α p) p.box := by
  obtain ⟨fit,w⟩ := leaf_allow hp
  have v := (w.resolve_left ne).2
  rw [tilt,if_neg ne,field,if_neg (by simp [ho]),static_test _ _ _ rfl rfl,bulk,bulk,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [layer,coeff_flat a b fit v α hx ⟨hu.1.le,hu.2⟩]
  rfl

theorem layer_price (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hν : |P.ν| ≤ 6) (hα : ∀ z, |α z| ≤ 1) (ho : q.1.1.1 = false)
    (hp : p ∈ tree m L j t q c) (h : THist) :
    bulk p.box (layer P t q c α h) ≤
      2000 * p.box.s ^ (2+P.σ) + test P m h (tilt q c t α p) p.box := by
  by_cases ne : p.j = 0
  · have w : p.side = 1 := by rw [Pad.side,ne,pow_zero]
    rw [tilt,if_pos ne,static_test _ _ _ rfl rfl,Pi.zero_apply,zero_mul,add_zero]
    have r := bulk_ub p.box (fun x => layer_int a b hν hα q h x p.box)
      (layer_le a b hν hα q h)
    simpa only [Pad.vol,Pad.width,w,Nat.cast_one,one_pow,Real.one_rpow] using r
  · rw [layer_piece a b ho hp ne]
    exact le_add_of_nonneg_left (by rw [Pad.width]; positivity)

theorem test_vertical (hm : 2 ≤ m) (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hν : |P.ν| ≤ 6) (hα : ∀ z, |α z| ≤ 1) (ho : q.1.1.1 = false)
    (j : ℕ) : TestGrid P j t q c α := by
  intro h _ _
  have D := tree_div hm j t q c (L:=L)
  have w := layer_int a b hν hα q h
  have eq := bulk_sum (FHG.tbox m m) (fun x => w x _)
  rw [tlen hm,show (FHG.tbox m m).t0 = 0 by rfl] at eq
  rw [vertical_law a b hν hα ho,← eq,bulk_split D (fun x => w x _)]
  refine le_trans (Finset.sum_le_sum fun p hp => layer_price a b hν hα ho hp h) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))

theorem test_grid (hm : 2 ≤ m) (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hν : |P.ν| ≤ 6) (hα : ∀ z, |α z| ≤ 1) (q : Prism i)
    (j : ℕ) : TestGrid P j t q c α := by
  cases e : q.1.1.1 with
  | false => exact test_vertical hm a b hν hα e j
  | true => exact test_horizontal _ hm a b e hα j

end Oct
end FH.DT
#print axioms FH.DT.Oct.test_grid

