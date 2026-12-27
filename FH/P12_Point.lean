/- The lattice hat sends the absolute charge of one source to at most one unit in total. -/
import FH.SH_HConserve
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
open FH.HX.Cu

theorem clock_eq (x : Site) (u : ℝ) (p : Pos) :
    mark x (xy p) * hat p.2.2 u =
      (if clock x ⌊u⌋ = p then 1-(u-⌊u⌋) else 0) +
      (if clock x (⌊u⌋+1) = p then u-⌊u⌋ else 0) := by
  have he (l : ℤ) : clock x l = p ↔ x = xy p ∧ l = p.2.2 := by
    simp [clock,xy,Prod.ext_iff,and_assoc]
  simp only [hat_eq,he,mark,eq_sub_iff_add_eq]
  split_ifs <;> simp_all

theorem point_mass (x : Site) (u : ℝ) (z : ℝ) (hz : |z| ≤ 1) (S : Finset Pos) :
    ∑ p ∈ S, |z * (mark x (xy p) * hat p.2.2 u)| ≤ 1 := by
  have h (p : Pos) : 0 ≤ mark x (xy p)*hat p.2.2 u :=
    mul_nonneg (by unfold mark;split <;> norm_num) (hat_nn _ _)
  have e (p : Pos) : |z * (mark x (xy p) * hat p.2.2 u)| ≤ mark x (xy p) * hat p.2.2 u := by
    rw [abs_mul,abs_of_nonneg (h p)]
    exact mul_le_of_le_one_left (h p) hz
  refine (Finset.sum_le_sum fun p _ => e p).trans ?_
  simp only [clock_eq,Finset.sum_add_distrib,Finset.sum_ite_eq]
  split_ifs <;> linarith [Int.floor_le u,Int.lt_floor_add_one u]

theorem free_mark (y : Ev) (hy : y.2.ok Q.sites) (S : Finset Pos) :
    ∑ p ∈ S, |localSrc (xy p) (hat p.2.2) y| ≤ if y.2.isPin then (1:ℝ) else 0 := by
  rcases y with ⟨t,z⟩
  cases z with
  | move => simp [localSrc,FreeEvent.isPin]
  | pin x a b =>
    have hz : |((b.n-a.n:ℤ):ℝ)| ≤ 1 := by
      rcases (pinMove_spec a b hy.2).1 with h|h <;> rw [h] <;> norm_num
    simp only [localSrc,FreeEvent.isPin,if_true,impact,FH.B.siteDn,tmE,FreeEvent.units,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mark_mul,Unit1.dn]
    simpa only [mul_left_comm,mul_assoc,mul_comm] using point_mass x t _ hz S

end Thin
#print axioms Thin.free_mark
end FH.QG.SH.MF.Tr
