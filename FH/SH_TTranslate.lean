/-
  Uniform control under arbitrary translations. Interval averages preserve the same bound.
-/
import FH.SH_TBill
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

def Uniform (μ : Mean) (S : Finset Pos) (e f : Sheet) (δ C : ℝ) : Prop :=
  ∀ x, Bill μ S e (slide x f) δ C

namespace Uniform

theorem bill (h : Uniform μ S e f δ C) : Bill μ S e f δ C := by simpa using h 0

theorem bound (h : Uniform μ S e f δ C) (hd : δ ≤ ε) (hc : C ≤ K) :
    Uniform μ S e f ε K := fun x => (h x).bound hd hc

theorem tr (h : Uniform μ S e f δ C) (z : Pos) : Uniform μ S e (slide z f) δ C := by
  intro x
  rw [slide_slide];exact h _

theorem neg (h : Uniform μ S e f δ C) : Uniform μ S e (-f) δ C := by
  intro x
  rw [map_neg];exact (h x).neg

theorem add (h : Uniform μ S e f α A) (k : Uniform μ S e g β B) :
    Uniform μ S e (f+g) (α+β) (A+B) := by
  intro x
  rw [map_add];exact (h x).add (k x)

theorem sub (h : Uniform μ S e f α A) (k : Uniform μ S e g β B) :
    Uniform μ S e (f-g) (α+β) (A+B) := by
  intro x
  rw [map_sub];exact (h x).sub (k x)

theorem mul (h : Uniform μ S e f δ C) (ha : 0 ≤ α) :
    Uniform μ S e (α • f) (α*δ) (α*C) := by
  intro x
  rw [map_smul];exact (h x).mul ha

theorem avg {f : ℕ → Sheet} (hn : 0 < n)
    (h : ∀ i < n, Uniform μ S e (f i) δ C) :
    Uniform μ S e ((n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i) δ C := by
  intro x
  rw [map_smul,map_sum]
  exact Bill.avg hn fun i hi => h i hi x

theorem interval {f : ℕ → Sheet} (h : ∀ i < n, Uniform μ S e (f i) δ C) :
    Uniform μ S e (∑ i ∈ Finset.range n, f i) (n*δ) (n*C) := by
  intro x
  rw [map_sum];exact Bill.interval fun i hi => h i hi x

theorem mean (h : Uniform μ S e f δ C) (x : Pos) (hn : 0 < n) :
    Uniform μ S e (mix x n f) δ C := by
  rw [mix_eval,roll_eval]
  exact avg hn fun i _ => h.tr _

theorem total (h : Uniform μ S e f δ C) (x : Pos) (n : ℕ) :
    Uniform μ S e (roll x n f) (n*δ) (n*C) := by
  rw [roll_eval]
  exact interval fun i _ => h.tr _

theorem prefixAvg (x : Pos) (hn : 0 < n)
    (h : ∀ i < n, Uniform μ S e (roll x i f) δ C) :
    Uniform μ S e (drift x n f) δ C := by
  rw [drift_eval];exact avg hn h

theorem prefixBound (h : Uniform μ S e f δ C) (hd : 0 ≤ δ) (x : Pos) (hn : 0 < n) :
    Uniform μ S e (drift x n f) (n*δ) (n*C) := by
  refine prefixAvg x hn fun i hi => ?_
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  exact (h.total x i).bound (mul_le_mul_of_nonneg_right hi' hd)
    (mul_le_mul_of_nonneg_right hi' h.bill.price)

end Uniform

#print axioms Uniform.mean
#print axioms Uniform.prefixBound
end FH.QG.SH.MF.Tr
