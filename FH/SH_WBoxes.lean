/-
  Disjoint rectangular subfields with an optional common background. Energy is charged by the volumes of the actual subfields.
-/
import FH.SH_WSkin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}

structure Boxes (ι : Type) where
  I : Finset ι
  R : ι → Box
  z : ι → Fin 3 → ℝ
  b : Fin 3 → ℝ
  sep : (I : Set ι).PairwiseDisjoint fun i => region (R i)
  small : n3 b ≤ 1
  unit : ∀ i ∈ I, n3 (b + z i) ≤ 1

namespace Boxes
variable (t : Boxes ι)

def energy (Q : Box) :=
  2 * n3 t.b^2 * Q.vol + ∑ i ∈ t.I, 2 * n3 (t.z i)^2 * inVol (region (t.R i)) Q

def layer (σ : ℝ) (n : ℕ) (Q : Box) :=
  scale σ n * ∑ i ∈ t.I, inVol (skin (t.R i) n) Q

def area (w : ℝ) := ∑ i ∈ t.I, wide (t.R i) w ^ 2

def bulk := ∑ i ∈ t.I, n3 (t.z i)^2 * (t.R i).vol

theorem bulk_nn : 0 ≤ t.bulk :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (volume_nn _)

theorem area_nn (w : ℝ) : 0 ≤ t.area w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nn (Q : Box) : 0 ≤ t.energy Q :=
  add_nonneg (mul_nonneg (by positivity) (volume_nn _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (inVol_nn _ _))

theorem layer_nn (σ : ℝ) (n : ℕ) (Q : Box) : 0 ≤ t.layer σ n Q :=
  mul_nonneg (scale_nn _ _) (Finset.sum_nonneg fun _ _ => inVol_nn _ _)

theorem energy_sub : Subcost t.energy := by
  intro Q u p
  unfold energy
  rw [Finset.sum_add_distrib,← Finset.mul_sum,p.dv.vol,Finset.sum_comm]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (inVol_sub (region_meas (t.R i)) p) (by positivity)

theorem layer_sub (σ : ℝ) (n : ℕ) : Subcost (t.layer σ n) := by
  intro Q u p
  unfold layer
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (scale_nn _ _)
  exact inVol_sub (skin_meas (t.R i) n) p

theorem energy_le (Q : Box) :
    t.energy Q ≤ 2 * n3 t.b ^ 2 * Q.vol + 2 * t.bulk := by
  unfold energy bulk
  rw [Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (inVol_le (region_vol (t.R i)).le (volume_nn _) Q) (by positivity)

theorem n3_square (a b : Fin 3 → ℝ) : n3 (a+b)^2 ≤ 2*n3 a^2 + 2*n3 b^2 := by
  unfold n3
  simp only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (a i-b i)]

theorem inside {i : ι} (hi : i ∈ t.I) (h : region Q ⊆ region (t.R i)) :
    n3 (t.b + t.z i)^2 * Q.vol ≤ t.energy Q := by
  have he := mul_le_mul_of_nonneg_right (n3_square t.b (t.z i)) (volume_nn Q)
  rw [add_mul] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [← inVol_eq h]
  exact Finset.single_le_sum (f:=fun j => 2*n3 (t.z j)^2 * inVol (region (t.R j)) Q)
    (fun _ _ => mul_nonneg (by positivity) (inVol_nn _ _)) hi

theorem outside (Q : Box) : n3 t.b^2 * Q.vol ≤ t.energy Q := by
  refine le_add_of_le_of_nonneg ?_
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (inVol_nn _ _))
  exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (n3 t.b)]) (volume_nn _)

end Boxes

#print axioms Boxes.inside
#print axioms Boxes.energy_le
end FH.QG.SH.MF
