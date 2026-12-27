/-
FH.An_Bound. The head is at most one period from the central copy in each separate coordinate.
-/
import FH.An_Index
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
theorem step_size {p q : Site × ℝ} (t : FHG.EdgeKind p q) :
    |p.1.1-q.1.1| ≤ 1 ∧ |p.1.2-q.1.2| ≤ 1 ∧ |p.2-q.2| ≤ 1 := by
  rcases t with ⟨a,b,-⟩|⟨a,j,b⟩|⟨a,b⟩
  · unfold adjacent at a
    rw [b,sub_self,abs_zero,abs_le,abs_le]
    exact ⟨by omega,by omega,zero_le_one⟩
  · rw [a,sub_self,sub_self,abs_zero,abs_le]
    refine ⟨zero_le_one,zero_le_one,?_⟩
    rcases b with ⟨x,y⟩|⟨x,y⟩ <;> constructor <;> linarith
  rw [a,sub_self,sub_self,abs_zero,abs_le]
  refine ⟨zero_le_one,zero_le_one,?_⟩
  rcases b with (x|x)|(x|x) <;> constructor <;>
    linarith [Int.floor_le p.2,Int.lt_floor_add_one p.2,Int.le_ceil p.2,Int.ceil_lt_add_one p.2,
      Int.floor_le q.2,Int.lt_floor_add_one q.2,Int.le_ceil q.2,Int.ceil_lt_add_one q.2]

theorem small_div {a b : ℤ} (h : 0 ≤ a ∧ a < (d:ℤ)) (h' : |a-b| ≤ 1) :
    -1 ≤ b / d ∧ b / d ≤ 1 := by
  have dp : 0 < (d:ℤ) := by omega
  rw [abs_le] at h'
  have hi : b/d < 2 := (Int.ediv_lt_iff_lt_mul dp).mpr (by omega)
  exact ⟨(Int.le_ediv_iff_mul_le dp).mpr (by omega),by omega⟩

theorem small_time {a b : ℝ} (t : 0 ≤ a ∧ a < (J:ℝ)) (v : |a-b| ≤ 1) :
    -1 ≤ ⌊b/J⌋ ∧ ⌊b/J⌋ ≤ 1 := by
  have j : 0 < (J:ℝ) := by linarith
  have jn : 0 < J := by exact_mod_cast j
  have j1 : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J from jn)
  rw [abs_le] at v
  have hi : ⌊b/J⌋ < 2 := Int.floor_lt.mpr ((div_lt_iff₀ j).mpr (by push_cast; linarith))
  exact ⟨Int.le_floor.mpr ((le_div_iff₀ j).mpr (by push_cast; linarith)),by omega⟩

theorem nearby (h : FHG.GraphOkT d J G) (p : Rooted G) (i : Fin G.E) :
    offset d J (G.edge i).tl₀ ∈ cps 1 ∧ offset d J (G.edge i).hd₀ ∈ cps 1 := by
  obtain ⟨c,t⟩ := h.dom (G.edge i).tl
  rw [FH.R4.mem_bx] at c
  have w := step_size (h.kind i)
  rw [p i] at w ⊢
  rw [R4.mem_cps (by norm_num),R4.mem_cps (by norm_num)]
  exact ⟨⟨small_div c.1 (by simp),small_div c.2 (by simp),small_time t (by simp)⟩,
    ⟨small_div c.1 w.1,small_div c.2 w.2.1,small_time t w.2.2⟩⟩

#print axioms nearby
end FHG.Anchor
