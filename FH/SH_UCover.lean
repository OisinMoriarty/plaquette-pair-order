/-
  A common lattice majorant for real translations, paid by a discrete energy and the variation of the boundary error.
-/
import FH.SH_UFace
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

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

theorem scaled_four (x : ℝ) : hfun (4*x) ≤ 16*hfun x := by
  rw [hfun,hfun,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
  exact min_le_min (by ring_nf;exact le_rfl) (by linarith [abs_nonneg x])

theorem compare_flux (hr : 0 < r) {a b c : ℝ} (he : |a-b| ≤ c) :
    hfun (a/r^2) ≤ 32*hfun (|b|/(2*r)^2) + 32/(2*r)^2*|c| := by
  have hz := gain_add (by positivity : 0 < (2*r)^2) b (a-b)
  rw [add_sub_cancel,gain,gain] at hz
  have h₁ : hfun (a/r^2) ≤ 16*hfun (|a|/(2*r)^2) := by
    have hr' : hfun (a/r^2) = hfun (|a|/r^2) := by
      simp [hfun,div_pow,abs_div]
    rw [hr',show |a|/r^2 = 4*(|a|/(2*r)^2) by field_simp;ring]
    exact scaled_four _
  apply h₁.trans
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2*r)^2)).mp
  rw [mul_add,←mul_assoc _ _ |c|,mul_div_cancel₀ _ (by positivity)]
  linarith only [hz,he,le_abs_self c]

namespace Patch
variable (R : Patch)

def cover (F : Field) (e : Sheet) : Sheet := fun fl p =>
  32*hfun (R.normFlux F fl p) + 32/R.r^2*|e fl p|

theorem cover_paid (hf : Paid μ (R.total F S) A) (he : Variation μ e B) :
    Paid μ (fun fl => ∑ p ∈ S, R.cover F e fl p) (32*A + 32/R.r^2*B) := by
  simp only [cover,Finset.sum_add_distrib,←Finset.mul_sum]
  exact (hf.mul (by norm_num : (0:ℝ) ≤ 32)).add ((he S).mul (by positivity))

theorem cover_face (h : Pure μ H) (hl : μ.live fl) (hi : Margin H.Q S o n R.a R.b)
    (hn : 0 < n) (hp : p ∈ S) (hs : 0 ≤ s) (hs' : s < 2) (ht : 0 ≤ t) (ht' : t < 2)
    (hr : 0 < r) (hr' : R.r = 2*r) :
    hfun (face H o s t R.a R.b fl p / r^2) ≤
      R.cover (field H o) (fringe H o R.a R.b) fl p := by
  rw [cover,normFlux,hr']
  exact compare_flux hr (h.bound hl hi hn hp hs hs' ht ht')
end Patch

#print axioms Patch.cover_paid
#print axioms Patch.cover_face
end FH.QG.SH.MF.Tr
