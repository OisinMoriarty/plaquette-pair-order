/-
FH.Qt17_Successor. F.17 test 4. Assign the entire price of a successive gap to the earlier move. This also pays for any later move on a sublist.
-/
import FH.Cn17_Limit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

open FHGR (gs nx gs_cons gaps_sorted)
variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}

def fee (p g : ℝ) := logp (p/g)
theorem nn (p g : ℝ) : 0 ≤ fee p g := le_max_left .. 

theorem next_le (hp : 0 < p) (s : (x::L).Pairwise (· < ·)) (h : y ∈ L) :
    fee p (y-x) ≤ nx (fee p) x L := by
  cases L with
  | nil => simp at h
  | cons z L =>
    obtain ⟨t,r⟩ := List.pairwise_cons.mp s
    have k : x < z := t _ List.mem_cons_self
    have m : z ≤ y := by
      rcases List.mem_cons.mp h with e|e
      · exact e.ge
      · exact ((List.pairwise_cons.mp r).1 y e).le
    exact gap_cmp hp le_rfl (sub_pos.mpr k) (sub_le_sub_right m _)

theorem assign (hp : 0 < p) (s : L.Pairwise (· < ·)) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (L.map f).sum = gs (fee p) L ∧
      ∀ x ∈ L, ∀ y ∈ L, x < y → fee p (y-x) ≤ f x := by
  induction L with
  | nil => exact ⟨fun _ => 0,fun _ => le_rfl,rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨lt,st⟩ := List.pairwise_cons.mp s
    obtain ⟨f,pos,sum,cover⟩ := ih st
    let g := fun t => if t = a then nx (fee p) a L else f t
    have tail : ∀ t ∈ L, g t = f t := fun t ht => if_neg (lt t ht).ne'
    have head : g a = nx (fee p) a L := if_pos rfl
    refine ⟨g,?_,?_,?_⟩
    · intro t
      by_cases e : t = a
      · rw [e,head]
        cases L with
        | nil => exact le_rfl
        | cons => exact nn ..
      rw [show g t = f t from if_neg e]
      exact pos _
    · rw [List.map_cons,List.sum_cons,head,List.map_congr_left tail,sum,gs_cons]
    intro x hx y hy z
    rcases List.mem_cons.mp hx with rfl|u
    · rw [head]
      exact next_le hp s ((List.mem_cons.mp hy).resolve_left z.ne')
    rw [tail _ u]
    exact cover _ u _ ((List.mem_cons.mp hy).resolve_left ((lt _ u).trans z).ne') z

#print axioms assign
end FH.Qt17
