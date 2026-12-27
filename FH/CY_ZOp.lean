/-
Covariance in both the c and the even local operator, for an arbitrary site permutation.
-/
import FH.CY_ZRow
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {S : Type} [Fintype S] {o : S → ℕ} {e : S ≃ S}

variable [DecidableEq S] {s t : S → Loc} {x : S}

def spatialSign (o : S → ℕ) (e : S ≃ S) (s : S → Loc) : ZMod 2 :=
  inversions o e (parSite s)

theorem emb_move (e : S ≃ S) (x : S) (O : Matrix Loc Loc ℂ) (s t : S → Loc) :
    HI.emb (e x) O (relocate e s) (relocate e t) = HI.emb x O s t := by
  have h : (∀ y, y ≠ e x → relocate e s y = relocate e t y) ↔ ∀ y, y ≠ x → s y = t y := by
    rw [← e.forall_congr_right]
    simp only [relocate_at,ne_eq,Equiv.apply_eq_iff_eq]
  simp only [emb_entry,relocate_at,h]

theorem cOp_entry (o : S → ℕ) (x : S) (m : LMode) (s t : S → Loc) :
    cOp o x m s t = AR.sg (row o x s) * HI.emb x (cLoc m) s t := by
  rw [row_mul,cOp,diagonal_mul]

theorem add_eq_odd (a b : ℕ) (h : (a+b)%2 = 1) : (b : ZMod 2) = 1 + (a:ZMod 2) := by
  have h' := (ZMod.natCast_eq_one_iff_odd).mpr (Nat.odd_iff.mpr h)
  rw [Nat.cast_add] at h'
  rw [← h',add_comm (a:ZMod 2),add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem add_eq_even (a b : ℕ) (h : a%2 = b%2) : (b : ZMod 2) = (a:ZMod 2) := by
  have h' := (ZMod.natCast_eq_zero_iff_even).mpr
    (Nat.even_iff.mpr (show (a+b)%2=0 by omega))
  rw [Nat.cast_add] at h'
  conv_lhs => rw [← zero_add (b:ZMod 2),← CharTwo.add_self_eq_zero (a:ZMod 2),add_assoc,h',add_zero]

theorem cOp_cross (ho : Function.Injective o) (e : S ≃ S) (x : S) (m : LMode) :
    Crosses (relocate e) (spatialSign o e) (cOp o x m) (cOp o (e x) m) := by
  intro s t
  rw [cOp_entry,cOp_entry,emb_move]
  by_cases h : HI.emb x (cLoc m) s t = 0
  · simp [h]
  rw [emb_entry] at h
  split at h <;> try contradiction
  rename_i he
  have heq : parSite t = oddAt x + parSite s := by
    funext y
    by_cases hy : y = x
    · subst y; simp only [Pi.add_apply,oddAt,if_true,parSite]; exact add_eq_odd _ _ (cl_par h)
    simp [Pi.add_apply,oddAt,parSite,← he _ hy,hy]
  unfold spatialSign
  rw [odd_shift ho e heq,← mul_assoc,← z_add,add_comm (row o x s),add_assoc,
    CharTwo.add_self_eq_zero,add_zero]

theorem even_cross (o : S → ℕ) (e : S ≃ S) (x : S) {O : Matrix Loc Loc ℂ} (hO : EvL O) :
    Crosses (relocate e) (spatialSign o e) (HI.emb x O) (HI.emb (e x) O) := by
  intro s t
  rw [emb_move,emb_entry]
  split
  case isFalse => rw [mul_zero]
  rename_i he
  by_cases h : O (s x) (t x) = 0
  · simp [h]
  have heq : parSite t = parSite s := by
    funext y
    by_cases hy : y = x
    · subst y; exact add_eq_even _ _ (hO _ _ h)
    unfold parSite;rw [he y hy]
  unfold spatialSign
  rw [heq,CharTwo.add_self_eq_zero,z_0,one_mul]

#print axioms even_cross
#print axioms cOp_cross
end FH.CY.GT
