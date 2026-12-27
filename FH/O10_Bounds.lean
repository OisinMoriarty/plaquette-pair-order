/-
FH.O10_Bounds. Transfer to the slab statement from nonnegative path integrals with fixed end words.
-/
import FH.O10_Entries
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.O10
open FH FHG Classical
local notation "er" => ENNReal.ofReal
variable {ι : Type} [Fintype ι] {B : ℝ} {L u v : ℕ} {Z : ℕ → ℝ≥0∞}
variable {W : ℕ → ι → ι → ℝ≥0∞}

theorem diag_bound (W : ℕ → ι → ι → ℝ≥0∞) (u : ℕ) :
    ∑ i, W u i i ≤ whole W u :=
  Finset.sum_le_sum fun i hi => Finset.single_le_sum (f:=W u i) (fun _ _ => zero_le _) hi

namespace Bounds
variable (b : Bounds W Z L B)
include b

theorem whole_fin (p : 1 ≤ u) : whole W u ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => b.fin u p i j

theorem zfin (p : 1 ≤ u) : Z u ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr fun i _ => b.fin u p i i)) (b.opn u p)

theorem transfer : Transfer (entries W) Z L B := by
  let f := (Fintype.equivFin ι).symm
  refine ⟨b.dim,fun u _ => entries_nn W u,?_,?_,?_,?_,?_,?_,fun _ p => b.zfin p⟩
  · intro u p
    rw [mass_eq (b.fin u p)]
    exact ENNReal.toReal_pos (b.pos u p).ne' (b.whole_fin p)
  · intro u v p q i j
    rw [entries_product (b.fin u p) (b.fin v q)]
    have e := ENNReal.toReal_mono (dot_ne_top (b.fin u p) (b.fin v q) _ _)
      (b.cut u v p q (f i) (f j))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at e
    exact e
  · intro u v p q i j
    rw [entries_product (b.fin u p) (b.fin v q)]
    have e := ENNReal.toReal_mono (b.fin (u+v) (by omega) _ _)
      (b.glue u v p q (f i) (f j))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at e
    exact e
  · intro u p
    ext i j
    exact congrArg ENNReal.toReal (b.flip u p (f j) (f i))
  · intro u p
    rw [trace_eq (b.fin u p),ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun i _ => b.fin u p i i)]
    exact b.shut u p
  · intro u p
    rw [mass_eq (b.fin u p),ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (b.whole_fin p)]
    exact (b.opn u p).trans (mul_le_mul_left' (diag_bound W u) _)

theorem slab (hL : 1 ≤ L) (hb : 0 ≤ B) :
    FHGR.Slab Z L (2*B) (free (entries W)) :=
  b.transfer.slab hL hb
end Bounds
#print axioms Bounds.slab
end FH.O10
