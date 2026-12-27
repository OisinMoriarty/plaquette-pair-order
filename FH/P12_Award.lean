/- The award is attached only to a qualifying central slab at the chosen stopping depth. -/
import FH.P12_Cases
import FH.P12_Size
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

def wins (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3) (B τ₀ : ℝ) : Test :=
  fun fl p => Prize H R hb o fl p (R.stop (field H o) B fl p)
    (R.normFlux (field H o) fl p) B τ₀

open Classical in
def award (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3) (B τ₀ : ℝ) : Sheet :=
  fun fl p => if wins R hb H o B τ₀ fl p then hfun (R.normFlux (field H o) fl p) else 0

theorem award_nn (B τ₀ : ℝ) :
    0 ≤ award R hb H o B τ₀ fl p := by
  unfold award;split <;> first | exact h_nn _ | exact le_rfl

theorem award_paid (h : H.Tests μ o A (C*(n:ℝ)^σ) L t) (he : Strong A ε)
    (hs : Size R S n C σ ε K B τ₀) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hc : 0 ≤ C) (ht : 0 ≤ t) (hw : t ≤ 256*n)
    (hb : 0 < R.b) :
    Paid μ (fun fl => ∑ p ∈ S, award R hb H o B τ₀ fl p) (65536/ε*(L+2)) := by
  classical
  simp only [award,←Finset.sum_filter]
  exact paid (hb:=hb) (d:=R.stop (field H o) B) h he hs hL hσ hc ht hw
    (fun fl => S.filter (wins R hb H o B τ₀ fl)) (fun _ _ => Finset.filter_subset _ _)
    (fun _ _ _ hp => (Finset.mem_filter.mp hp).2)

theorem choose (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3) (B τ₀ : ℝ)
    (hB : 1 ≤ B) (fl : FreeList) (p : Pos) :
    let F := field H o
    let d := R.stop F B
    R.center F d fl p = broad R F d fl p ∨
    |R.center F d fl p| ≤ |mismatch R H o (d fl p) fl p| + |R.raw F fl p|/4 ∨
    hfun (R.normFlux F fl p) ≤ τ₀^2 + award R hb H o B τ₀ fl p := by
  classical
  intro F d
  rcases (R.stop_le F B fl p).eq_or_lt with h|h
  · exact Or.inl (broad_at h).symm
  right
  by_cases hc : cost R (d fl p) * R.normFlux F fl p ≤ 4 * |vessel H R hb o fl p (d fl p)|
  · right
    by_cases hτ : τ₀ ≤ R.normFlux F fl p
    · have hw : wins R hb H o B τ₀ fl p :=
        ⟨h.le,R.normFlux_nn _ _ _,R.afford F B hB fl p,R.full F B h,hτ,hc⟩
      rw [award,if_pos hw]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · exact (min_le_left _ _).trans ((pow_le_pow_left₀ (R.normFlux_nn _ _ _) (le_of_not_ge hτ) 2).trans
        (le_add_of_nonneg_right (award_nn _ _)))
  · exact Or.inl (center_small hb hc)

end Thin
#print axioms Thin.award_paid
#print axioms Thin.choose
end FH.QG.SH.MF.Tr
