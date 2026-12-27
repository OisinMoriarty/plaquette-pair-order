/- Both free pins and prescribed source nodes are charged. Loose edges have no independent charge. -/
import FH.P12_Point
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

theorem raw_tv (hy : good H fl) (S : Finset Pos) :
    ∑ p ∈ S, |rawSrc fl (xy p) (hat p.2.2)| ≤ (nPins fl:ℝ) := by
  unfold rawSrc
  refine (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ =>
    free_mark (Q:=H.Q) (fl.2.1 i,fl.2.2 i) (hy i) S).trans_eq ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem label_src (hg : GraphOk H.Q H.G) (i : Fin H.G.N) :
    |((H.G.node i).src:ℝ)| ≤ 1 := by
  cases he : H.G.node i with
  | station => simp [Node.src]
  | phys =>
    obtain h|h|h := hg.src _ _ _ _ _ _ _ he <;> simp [Node.src,h]

open Classical in
theorem graph_tv (hg : GraphOk H.Q H.G) (S : Finset Pos) :
    ∑ p ∈ S, |forced H (xy p) (hat p.2.2)| ≤ (nSrc H.Q H.G:ℝ) := by
  unfold forced
  refine (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  have hi (i : Fin H.G.N) :
      (∑ p ∈ S, |if (H.G.node i).In H.Q then
        ((H.G.node i).src:ℝ) * lead (xy p) (hat p.2.2) (H.G.node i) else 0|) ≤
        if (H.G.node i).In H.Q ∧ (H.G.node i).src ≠ 0 then (1:ℝ) else 0 := by
    by_cases h : (H.G.node i).In H.Q
    · by_cases g : (H.G.node i).src = 0
      · simp [g]
      · simp only [if_pos h,if_pos (And.intro h g)]
        exact point_mass _ _ _ (label_src hg i) S
    · simp [h]
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem total_tv (hg : GraphOk H.Q H.G) (hy : good H fl) (S : Finset Pos) :
    ∑ p ∈ S, |sources H fl p| ≤ ((H.hist fl).M:ℝ) := by
  refine (Finset.sum_le_sum fun p _ => abs_add_le
    (rawSrc fl (xy p) (hat p.2.2)) (forced H (xy p) (hat p.2.2))).trans ?_
  rw [Finset.sum_add_distrib,MHist.M,Nat.cast_add]
  exact add_le_add (raw_tv hy S) (graph_tv hg S)

end Thin
#print axioms Thin.total_tv
end FH.QG.SH.MF.Tr
