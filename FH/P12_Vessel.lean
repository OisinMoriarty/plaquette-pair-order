/- Each selected slab reads the same physical current as the corresponding hard lattice field. -/
import FH.P12_Depth
import FH.P12_Variation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Thin

theorem vessel_eq (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3)
    (fl : FreeList) (p : Pos) (k : ℕ) :
    vessel H R hb o fl p k = roll X (2^k) (plate R.a R.b
      (turn o (slide (offset o) (hard H o)))) fl p := by
  simp only [vessel,slab,plate,turn_roll]
  fin_cases o
  · change H.J 0 (brick _ _ _ _ hb) _ = turn 0 (roll X (2^k) (plate R.a R.b _)) fl p
    simp only [turn,plate,←slide_roll,slide_apply]
    rw [← plate,grid_eval,hard_total _ _ _ _ _ _ hb]
    rfl
  · change H.J 1 (brick _ _ _ _ hb) _ =
      turn 1 (roll Y (2^k) (roll X R.a (roll Z R.b _))) fl p
    rw [roll_comm Y X]
    simp only [turn,←slide_roll,slide_apply]
    rw [← plate,grid_eval,hard_total _ _ _ _ _ _ hb]
    rfl
  · change H.J 2 (brick _ _ _ _ (Nat.two_pow_pos _)) _ =
      turn 2 (roll Z (2^k) (roll Y R.a (roll X R.b _))) fl p
    rw [roll_comm Y X,roll_comm Z X,roll_comm Z Y]
    simp only [turn,←slide_roll,slide_apply]
    rw [← plate,grid_eval,hard_total _ _ _ _ _ _ (Nat.two_pow_pos _)]
    rfl

end Thin
#print axioms Thin.vessel_eq
end FH.QG.SH.MF.Tr
