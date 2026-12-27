/-
  Convert the weighted dyadic strip estimate to the truncated square of the normalized face flux.
-/
import FH.SH_TDyadic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

namespace Patch
variable (H : Patch) {d : Depth}

def normFlux (F : Field) (fl : FreeList) (p : Pos) := |H.raw F fl p|/H.r^2

def test (F : Field) : Sheet := fun fl p => min (H.normFlux F fl p) 1

def total (F : Field) (S : Finset Pos) := fun fl => ∑ p ∈ S, hfun (H.normFlux F fl p)

theorem normFlux_nn (F : Field) (fl : FreeList) (p : Pos) : 0 ≤ H.normFlux F fl p := by
  unfold normFlux;positivity

theorem test_nn (F : Field) (fl : FreeList) (p : Pos) : 0 ≤ H.test F fl p :=
  le_min (H.normFlux_nn F fl p) zero_le_one

theorem test_le (F : Field) (fl : FreeList) (p : Pos) : |H.test F fl p| ≤ 1 := by
  rw [abs_of_nonneg (H.test_nn F fl p)];exact min_le_right _ _

theorem test_eq (F : Field) (fl : FreeList) (p : Pos) :
    |H.test F fl p| * |H.raw F fl p| = H.r^2*hfun (H.normFlux F fl p) := by
  rw [abs_of_nonneg (H.test_nn F fl p)]
  exact (gain_eq (pow_pos H.pos 2) _).symm

theorem test_sq (F : Field) (fl : FreeList) (p : Pos) :
    H.r^2 * (H.test F fl p)^2 ≤ H.r^2*hfun (H.normFlux F fl p) := by
  rw [mul_comm]
  exact gain_sq (pow_pos H.pos 2) _

def Middle (μ : Mean) (S : Finset Pos) (F : Field) (d : Depth) (C : ℝ) :=
  Paid μ (fun fl => ∑ p ∈ S, (|H.test F fl p| * |H.center F d fl p| -
    1/4 * (H.r^2*hfun (H.normFlux F fl p)))) (H.r^2*C)

theorem middle_of (h : Bill μ S (H.test F) (H.center F d) (H.r^2/4) (H.r^2*C)) :
    H.Middle μ S F d C := by
  refine Paid.shrink h fun fl _ => Finset.sum_le_sum fun p _ => ?_
  linarith only [H.test_sq F fl p]

theorem trace (hl : Local μ S F P (2^H.m) H.a H.b)
    (hd : ∀ fl, μ.live fl → ∀ p ∈ S, d fl p ≤ H.m)
    (hs : 0 < σ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : H.levels μ S F P (H.test F) d A B σ M) (hm : H.Middle μ S F d C) :
    Paid μ (H.total F S) (2 * (H.allCost A B σ M + C)) := by
  have t := H.edge_bill hs hA hB h
  have he := (Paid.add t hm).mul (show 0 ≤ 2/H.r^2 by positivity)
  have hr := H.pos
  refine he.mono ?_ (le_of_eq (by field_simp))
  intro fl hf
  rw [total,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have ht : |H.raw F fl p| ≤ |H.edge F P d fl p| + |H.center F d fl p| := by
    rw [H.decompose hl hf hp (hd fl hf p hp)]
    exact abs_add_le _ _
  have hw := mul_le_mul_of_nonneg_left ht (abs_nonneg (H.test F fl p))
  rw [H.test_eq] at hw
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hn : 0 ≤ H.r^2*hfun (H.normFlux F fl p) :=
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (H.test_sq F fl p)
  linarith only [hw,hn,H.test_sq F fl p]

end Patch

#print axioms Patch.trace
end FH.QG.SH.MF.Tr
