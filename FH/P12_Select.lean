/- One energy bound across every position, every depth and arbitrary history-dependent support. -/
import FH.P12_Column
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

theorem paid (h : H.Tests μ o A (C*(n:ℝ)^σ) L t) (he : Strong A ε)
    (hs : Size R S n C σ ε K B τ₀) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hc : 0 ≤ C) (ht : 0 ≤ t) (hw : t ≤ 256*n)
    (V : FreeList → Finset Pos) (hv : ∀ fl, μ.live fl → V fl ⊆ S)
    (hy : ∀ fl, μ.live fl → ∀ p ∈ V fl, Prize H R hb o fl p (d fl p) (x fl p) B τ₀) :
    Paid μ (fun fl => ∑ p ∈ V fl, hfun (x fl p)) (65536/ε*(L+2)) := by
  have t := Paid.sum (strips n) fun j _ => stripe_paid h he hs hL hσ hc ht hw V hv hy j
  refine t.mono (fun fl _ =>
    (Finset.sum_fiberwise_of_maps_to (fun p (_ : p ∈ V fl) => stripe_ok hs.npos p) _).symm.le) ?_
  have hr := R.pos
  have hp := he.pos
  rw [Finset.sum_const,nsmul_eq_mul,strips_card]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.short 2) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity)).trans_eq ?_
  field_simp
  ring

end Thin
#print axioms Thin.paid
end FH.QG.SH.MF.Tr
