/-
Moving a single odd local state accounts for the change of the preceding parity.
-/
import FH.CY_ZMat
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {S : Type} [Fintype S] {o : S → ℕ} {e : S ≃ S}

variable [DecidableEq S] {s t : S → Loc} {x : S}

omit [Fintype S] [DecidableEq S] in
def relocate (e : S ≃ S) {T : Type} : (S → T) ≃ (S → T) :=
  Equiv.arrowCongr e (Equiv.refl T)

omit [Fintype S] [DecidableEq S] in
@[simp] theorem relocate_at (e : S ≃ S) {T : Type} (a : S → T) (x : S) :
    relocate e a (e x) = a x := by simp [relocate]

def oddAt (x : S) (u : S) : ZMod 2 := if u = x then 1 else 0
def parSite (s : S → Loc) (u : S) : ZMod 2 := pL (s u)

def row (o : S → ℕ) (x : S) (s : S → Loc) : ZMod 2 :=
  ∑ y, if o y < o x then parSite s y else 0

theorem row_odd (o : S → ℕ) (x : S) (s : S → Loc) :
    precedence o (oddAt x) (parSite s) = row o x s := by
  unfold precedence
  rw [Finset.sum_eq_single x]
  · simp [oddAt,row]
  · intro y _ h
    simp [oddAt,h]
  simp

theorem odd_inversions (o : S → ℕ) (e : S ≃ S) (x : S) :
    inversions o e (oddAt x) = 0 := by
  unfold inversions reversePairs
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases hy : y = x <;> by_cases hz : z = x <;> simp [oddAt,hy,hz]

omit [DecidableEq S] in
theorem row_move (o : S → ℕ) (e : S ≃ S) (x : S) (s : S → Loc) :
    row o (e x) (relocate e s) = row (o ∘ e) x s := by
  unfold row
  rw [← Equiv.sum_comp e]
  simp only [parSite,relocate_at,Function.comp_apply]

theorem odd_shift (ho : Function.Injective o) (e : S ≃ S)
    (h : parSite t = oddAt x + parSite s) :
    inversions o e (parSite s) + inversions o e (parSite t) =
      row o x s + row o (e x) (relocate e s) := by
  rw [h,inversions_add ho,odd_inversions,row_odd,row_odd,row_move,zero_add,
    ← add_assoc,CharTwo.add_self_eq_zero,zero_add]

omit [DecidableEq S] in
theorem row_mul (o : S → ℕ) (x : S) (s : S → Loc) :
    AR.sg (row o x s) = ∏ y, if o y < o x then HI.sgn (nocc (s y)) else 1 := by
  rw [row,z_sum]
  refine Finset.prod_congr rfl fun y _ => ?_
  split
  · exact z_nat _
  exact z_0

#print axioms odd_shift
end FH.CY.GT
