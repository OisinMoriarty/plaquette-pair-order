/-
FH.Qt17_Clock. Test 4 cost on an actual candidate. The move subsequence may skip any number of moves. Each selected move can face at most two neighboring gaps.
-/
import FH.Qt17_Slot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}
variable {f : ℝ → ℝ} {A : Set ℝ}

def marked (R : Box) (fl : FreeList) (f : ℝ → ℝ) :=
  (((marks R fl).map fl.2.1).map f).sum

theorem member {i : Fin fl.1} (h : i ∈ marks R fl) : fl.2.1 i ∈ moveTimes fl := by
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
    ⟨List.mem_finRange _,by
      have g := (mem_marks.mp h).2
      cases e : fl.2.2 i <;> simp [e,walk,FreeEvent.isPin] at *⟩,rfl⟩

theorem clock_fee (ok : BP.Valid Q lam G fl) (hr : RankOk rk) (n : narrow R G)
    (m : ∀ t ∈ BP.times rk R G, t ∈ A)
    (a : ∀ x ∈ moveTimes fl, x ∉ A)
    (cost : Prices p A (moveTimes fl) f)
    (hq : 0 < q) (g : q ≤ p) (sd : q ≤ sep R) :
    ((gaps (recd rk Q lam G fl R).clock).map (fee q)).sum ≤ 2 * marked R fl f := by
  rw [clock_eq ok]
  refine (charge_sorted cost.pos ?_).trans (le_of_eq ?_)
  · intro x hx y hy e
    have k := gap_cmp hq g (sub_pos.mpr e) le_rfl
    rcases List.mem_append.mp hx with a|a <;> rcases List.mem_append.mp hy with b|b
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
      exact k.trans ((cost.free _ (member hi) _ (member hj) e).trans
        (le_add_of_nonneg_right (cost.pos _)))
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
      have r := cost.caps _ (member hi) y (m _ b)
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr e)] at r
      exact k.trans (r.trans (le_add_of_nonneg_right (cost.pos _)))
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp b
      have r := cost.caps _ (member hi) x (m _ a)
      rw [abs_of_pos (sub_pos.mpr e)] at r
      exact k.trans (r.trans (le_add_of_nonneg_left (cost.pos _)))
    · have z := sd.trans (caps_gap hr n b a e.ne')
      rw [abs_of_pos (sub_pos.mpr e)] at z
      rw [no_gap hq z]
      exact add_nonneg (cost.pos _) (cost.pos _)
  · have z : ((BP.times rk R G).map f).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hx
      exact cost.away _ fun h => a _ h (m _ mt)
    rw [List.map_append,List.sum_append,z,add_zero,marked]

#print axioms clock_fee
end FH.Qt17
