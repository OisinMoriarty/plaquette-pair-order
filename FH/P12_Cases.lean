/- The central term, split into a broad terminal rectangle, an affordable selected rectangle, and an absorbable remainder. -/
import FH.P12_End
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

def broad (R : Patch) (F : Field) (d : Depth) :=
  mask (Patch.last d R.m) (mix X (2^R.m) (R.raw F))

theorem broad_at (h : d fl p = R.m) :
    broad R F d fl p = R.center F d fl p := by
  rw [broad,mask,if_pos (show Patch.last d R.m fl p from h.symm),Patch.center,h]

theorem center_small (hb : 0 < R.b)
    (h : ¬ cost R (d fl p) * R.normFlux (field H o) fl p ≤
      4*|vessel H R hb o fl p (d fl p)|) :
    |R.center (field H o) d fl p| ≤
      |mismatch R H o (d fl p) fl p| + |R.raw (field H o) fl p|/4 := by
  rw [center_eq R hb]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(d fl p)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have hr := R.pos
  rw [cost,Patch.normFlux,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')] at h
  linarith

theorem absorb {raw edge central broad endFee t g r extra : ℝ}
    (hr : |raw| ≤ |edge| + |central|) (ht : |t| ≤ 1)
    (he : |t| * |raw| = r^2*g) (hs : r^2*t^2 ≤ r^2*g) (hp : 0 ≤ extra)
    (hc : central = broad ∨ |central| ≤ |endFee| + |raw|/4 ∨ g ≤ extra) :
    r^2/4*g ≤ |t| * |edge| - r^2/8*t^2 + (|t| * |broad| - r^2/4*t^2) +
      |endFee| + r^2*extra := by
  have h₀ := mul_le_mul_of_nonneg_left hr (abs_nonneg t)
  have h₁ := mul_nonneg (sq_nonneg r) hp
  have h₂ := abs_nonneg endFee
  have h₃ := mul_nonneg (abs_nonneg t) (abs_nonneg broad)
  have h₄ := mul_nonneg (abs_nonneg t) (abs_nonneg edge)
  have h₅ := mul_nonneg (sq_nonneg r) (sq_nonneg t)
  rcases hc with h|h|h
  · subst central
    linarith
  · linarith [mul_le_mul_of_nonneg_left h (abs_nonneg t),mul_le_of_le_one_left h₂ ht]
  · linarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

end Thin
#print axioms Thin.center_small
#print axioms Thin.absorb
end FH.QG.SH.MF.Tr
