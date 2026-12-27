/- The qualifying central-prism estimate in one residue class of tangential translates. -/
import FH.SH_LFee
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

theorem stripe_paid (h : H.Tests μ o A (C*(n:ℝ)^σ) L t) (he : Strong A ε)
    (hs : Size R S n C σ ε K B τ₀) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hc : 0 ≤ C) (ht : 0 ≤ t) (hw : t ≤ 256*n)
    (V : FreeList → Finset Pos) (hv : ∀ fl, μ.live fl → V fl ⊆ S)
    (hy : ∀ fl, μ.live fl → ∀ p ∈ V fl, Prize H R hb o fl p (d fl p) (x fl p) B τ₀)
    (j : Pos) :
    Paid μ (fun fl => ∑ p ∈ V fl with stripe n p = j, hfun (x fl p))
      ((L+2)/(ε/4*(R.r^2/1024))) := by
  classical
  have hr := R.pos
  refine selected (K:=K) (panel R hb o S) h he hL hs.npos ?_ _ (by positivity) ?_
  · simpa only [panel,Finset.card_product,Nat.cast_mul] using hs.entropy
  intro fl hl
  let T := (V fl).filter (fun p => stripe n p = j)
  have ha : R.a ≤ 2*n := by exact_mod_cast (show (R.a:ℝ) ≤ 2*n by linarith [R.left,hs.wide])
  have hu : R.b ≤ 2*n := by exact_mod_cast (show (R.b:ℝ) ≤ 2*n by linarith [R.right,hs.wide])
  have ht' : T ⊆ V fl := Finset.filter_subset _ _
  obtain ⟨W,hW,hdis,hy'⟩ := select (S:=T) (B:=B) (x fl) (fun p => (2:ℝ)^(d fl p))
    (fun p => region (slab o p (d fl p) R.a R.b hb))
    (fun p hp => by
      have y := hy _ hl p (ht' hp)
      exact ⟨y.pos,one_le_pow₀ (by norm_num),y.paid,y.full⟩)
    (fun p hp q hq => meet hb ha hu
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
  have good (p : Pos) (hp : p ∈ W) := hy _ hl p (ht' (hW hp))
  refine ⟨_,lift_list hb (d fl) (hW.trans (ht'.trans (hv _ hl)))
    (fun p hp => (good p hp).last) hdis,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (good _ hp).price hs he.pos hσ hc ht hw
  rw [Finset.sum_image (fun p _ q _ heq => congrArg Prod.fst heq)]
  refine (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ R.r^2 / 1024)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  change _ ≤ gainAt H R hb o fl p (d fl p)
  have := (good _ hp).gain_le
  unfold cost at this
  linarith only [this]

end Thin
#print axioms Thin.stripe_paid
end FH.QG.SH.MF.Tr
