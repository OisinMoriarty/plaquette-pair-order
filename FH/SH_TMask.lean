/-
  A patch and a history-dependent stopping depth. The mask records which dyadic steps are active at each position.
-/
import FH.SH_TStep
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

abbrev Depth := FreeList → Pos → ℕ
abbrev Test := FreeList → Pos → Prop
open Classical in
def mask (t : Test) (f : Sheet) : Sheet := fun fl p => if t fl p then f fl p else 0

theorem Bill.masked {t : Test} (h : Bill μ S (mask t e) f δ C) (hd : 0 ≤ δ) :
    Bill μ S e (mask t f) δ C := by
  refine Paid.shrink h fun fl _ => Finset.sum_le_sum fun p _ => ?_
  unfold mask
  split
  · exact le_rfl
  · simp only [abs_zero,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact sub_nonpos.mpr (mul_nonneg hd (sq_nonneg _))

structure Patch where
  a : ℕ
  b : ℕ
  r : ℝ
  m : ℕ
  left : (a:ℝ) ≤ r
  right : (b:ℝ) ≤ r
  top : 2*(2:ℝ)^m ≤ r

namespace Patch
variable (H : Patch)

theorem valid (k : ℕ) (hk : k ≤ H.m) : 2*((2^k:ℕ):ℝ) ≤ H.r := by
  push_cast
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
    zero_le_two).trans H.top

theorem one : 1 ≤ H.r := le_trans (by norm_num : (1:ℝ) ≤ 2) (by simpa using H.valid 0 (Nat.zero_le _))

theorem pos : 0 < H.r := zero_lt_one.trans_le H.one

def raw (F : Field) := plate H.a H.b F.nx

def before (d : Depth) (k : ℕ) : Test := fun fl p => k < d fl p
def last (d : Depth) (k : ℕ) : Test := fun fl p => k = d fl p

def part (F : Field) (P : Sheet) (d : Depth) (k : ℕ) :=
  mask (before d k) (change F P (2^k) H.a H.b) +
    mask (last d k) (finish F P (2^k) H.a H.b)

def center (F : Field) (d : Depth) : Sheet :=
  fun fl p => mix X (2^(d fl p)) (H.raw F) fl p

def edge (F : Field) (P : Sheet) (d : Depth) :=
  ∑ k ∈ Finset.range (H.m+1), H.part F P d k

end Patch

#print axioms Bill.masked
#print axioms Patch.valid
end FH.QG.SH.MF.Tr
