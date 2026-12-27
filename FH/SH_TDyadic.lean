/-
  Dyadic loss summation. The two volume terms are geometric and the source cost is paid once per depth.
-/
import FH.SH_TStop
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

def stages := Finset.range (H.m+1)

theorem stage_le (hk : k ∈ H.stages) : k ≤ H.m :=
  Nat.le_of_lt_succ (Finset.mem_range.mp hk)

theorem geom : ∑ k ∈ H.stages, (2:ℝ)^k ≤ H.r := by
  have h : ∀ m : ℕ, (∑ k ∈ Finset.range (m+1), (2:ℝ)^k) + 1 = 2*2^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ];linarith
  unfold stages
  linarith only [h H.m,H.top]

theorem series (hs : 0 < σ) : ∑ k ∈ H.stages, ((2:ℝ)^k)^σ ≤ seriesC σ * H.r^σ := by
  have h (m : ℕ) : ∑ k ∈ Finset.range (m+1), ((2:ℝ)^k)^σ ≤ seriesC σ * ((2:ℝ)^m)^σ := by
    induction m with
    | zero => simpa using series_le hs
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ',Real.mul_rpow (by norm_num) (by positivity)]
      refine (add_le_add ih le_rfl).trans_eq ?_
      rw [← add_mul,series_add hs,mul_assoc]
  refine (h H.m).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ hs.le) (zero_le_one.trans (series_le hs)))
  linarith [H.top,show (0:ℝ) ≤ 2^H.m by positivity]

def rate (A B σ v : ℝ) := A + B*v^(σ-1)

def allCost (A B σ M : ℝ) :=
  18*(A + B * seriesC σ * H.r^(σ-1)) + 3*M*(H.m+1)

def levels (μ : Mean) (S : Finset Pos) (F : Field) (P e : Sheet) (d : Depth) (A B σ M : ℝ) :=
  ∀ k ∈ H.stages, H.Scales μ S F P e k (H.r*(2^k)^2/144)
    (H.r*(2^k)^2*rate A B σ (2^k)) (M/2^k) d

theorem level_price (h : H.levels μ S F P e d A B σ M) (hk : k ∈ H.stages) :
    Bill μ S e (H.part F P d k) (H.r/8*2^k)
      (18*H.r*A*2^k + 18*H.r*B*((2:ℝ)^k)^σ + 3*H.r^2*M) := by
  have t := H.part_bill (h k hk)
  refine t.bound (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
    ring
  · unfold rate
    rw [Real.rpow_sub_one (by positivity : (2:ℝ)^k ≠ 0)]
    field_simp

theorem edge_bill (hs : 0 < σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : H.levels μ S F P e d A B σ M) :
    Bill μ S e (H.edge F P d) (H.r^2/8) (H.r^2 * H.allCost A B σ M) := by
  have hr := H.pos
  have t := Bill.sum H.stages (fun k hk => H.level_price h hk)
  refine t.bound ?_ ?_
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left H.geom (by positivity : 0 ≤ H.r/8)).trans_eq (by ring)
  · rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
      Finset.sum_const,show H.stages.card = H.m+1 from Finset.card_range _,nsmul_eq_mul]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left H.geom (by positivity))
      (mul_le_mul_of_nonneg_left (H.series hs) (by positivity))) le_rfl).trans_eq ?_
    push_cast
    rw [allCost,Real.rpow_sub_one hr.ne']
    field_simp

end Patch

#print axioms Patch.edge_bill
end FH.QG.SH.MF.Tr
