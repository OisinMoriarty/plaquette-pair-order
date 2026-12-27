/-
Choose a nonwrapping central subinterval in a cyclic patch of width eight times the test width. Every dyadic piece meeting the central interval stays inside the tested patch.
-/
import FH.DT_ExamPressure
import FH.DT_Interfaces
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


namespace Anchor
open Classical Net Oct Exam Inspect Squares
variable {m L i j k n a b : ℕ} [NeZero m] [NeZero L] {p : Pad} {t s : ℝ}
variable {x y : ZMod m} {u v : Spot} {h : THist} {c : Hues i} {P : Params}

def size (i : ℕ) := 2^(i-3)
def base (i : ℕ) (x : ZMod m) := if x.val+4*size i ≤ m then x.val else 0
def offset (i : ℕ) (x : ZMod m) : ℤ :=
  if x.val+4*size i ≤ m then x.val else (x.val:ℤ)-m
def heart (i : ℕ) (x : ZMod m) :=
  Finset.Ico (base i x + size i) (base i x + 2*size i)

theorem positive (i : ℕ) : 0 < size i := by unfold size; positivity

theorem eight (r : 3 ≤ i) : 8 * size i = 2^i := by
  rw [size,show 8 = 2^3 by decide,← pow_add,Nat.add_sub_of_le r]

theorem card_heart (i : ℕ) (x : ZMod m) : (heart i x).card = size i := by
  rw [heart,Nat.card_Ico]
  omega

theorem start_le (r : 3 ≤ i) (d : 2^i ≤ m) (x : ZMod m) : base i x + 4*size i ≤ m := by
  have := eight r
  unfold base
  split <;> omega

theorem below (r : 3 ≤ i) (d : 2^i ≤ m) (h : a ∈ heart i x) : a < m := by
  obtain ⟨c,b⟩ := Finset.mem_Ico.1 h
  have := start_le r d x
  omega

theorem disjoint (r : 3 ≤ i) (u : Net.apart i x y)
    (h : a ∈ heart i x) (k : a ∈ heart i y) : False := by
  have := eight r
  obtain ⟨u1,u2⟩ := Finset.mem_Ico.1 h
  obtain ⟨v1,v2⟩ := Finset.mem_Ico.1 k
  unfold base at u1 u2 v1 v2
  have xx := x.val_lt
  have yy := y.val_lt
  unfold Net.apart at u
  split_ifs at * <;> omega

theorem deep (r : 3 ≤ i) (h : a ∈ heart i x) (e : j ≤ a) (f : a < j+b)
    (k : b ≤ size i) {z : ℤ} (h1 : j ≤ z) (h2 : z < (j:ℤ)+b) :
    0 ≤ z - offset i x ∧ z - offset i x < (2:ℤ)^i := by
  have u := x.val_lt
  have w : (8:ℤ)*size i = (2:ℤ)^i := by exact_mod_cast eight r
  obtain ⟨p,q⟩ := Finset.mem_Ico.1 h
  unfold base at p q
  unfold offset
  split_ifs at * <;> omega

theorem offset_coord (i : ℕ) (x : ZMod m) : ((offset i x : ℤ) : ZMod m) = x := by
  unfold offset
  split <;> simp

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.deep

