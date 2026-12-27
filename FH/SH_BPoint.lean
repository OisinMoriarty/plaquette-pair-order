/-
  Side of a free crossing. Place the tangential coordinate one site
  inside the chosen elementary rectangle. It misses the outer rim
  even when the rectangle goes all the way to an outer edge.
-/
import FH.SH_BLinks
noncomputable section
namespace FH.QG.SH.B
open FH FH.QF FH.Fin FH.HX.Cu Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {A t : ℝ} {u : N3} {f : Face} {d : Frame Q m b r}

def midX (W : Box) (i : Idx P m) := xp W (dep P m) i + 1
def midY (W : Box) (i : Idx P m) := yp W (dep P m) i + 1
def point (W : Box) (δ z : Fin 2) (i : Idx P m) : Site :=
  if δ = 0 then (if z = 0 then W.x1 + W.L1 - 1 else W.x1, midY W i)
  else (midX W i, if z = 0 then W.x2 + W.L2 - 1 else W.x2)

theorem middle {p : ℕ → ℕ → ℤ} (h : Halving (fun j k => (p j k : ℝ)))
    {j i : ℕ} (hi : i < 2^j) (hg : p j i + 16 ≤ p j (i+1)) :
    (p 0 0 < p j i + 1 ∧ p j i + 1 < p 0 1 - 1) ∧
    ((p j i + 1 : ℤ) : ℝ) ∈ Set.Ico (p j i : ℝ) (p j (i+1)) := by
  have a := h.monotone j (Nat.zero_le i)
  have b := h.monotone j (show i+1 ≤ 2^j from hi)
  rw [h.zero] at a
  rw [h.last] at b
  simp only [Int.cast_le] at a b
  simp only [Set.mem_Ico, Int.cast_le, Int.cast_lt]
  omega

namespace Law
variable (h : Law d Pal P F A)
local notation "V" => (cell Q m d.hm r.y u)
include h

theorem point_x (i : Idx P m) :
    ((V).x1 < midX V i ∧ midX V i < (V).x1 + m - 1) ∧
    (midX V i : ℝ) ∈ ivl1 V (dep P m) i := by
  have e := middle (p := xp V) (halving1 (d.lattice u) .tlo) i.isLt (h.gap1 u i)
  exact ⟨by simpa [midX, xp, xplane] using e.1, e.2⟩
theorem point_y (i : Idx P m) :
    ((V).x2 < midY V i ∧ midY V i < (V).x2 + m - 1) ∧
    (midY V i : ℝ) ∈ ivl2 V (dep P m) i := by
  have e := middle (p := yp V) (halving2 (d.lattice u) .tlo) i.isLt (h.gap2 u i)
  exact ⟨by simpa [midY, yp, xplane] using e.1, e.2⟩

theorem point_mem (δ z : Fin 2) (i : Idx P m) : point V δ z i ∈ (V).sites := by
  have hx := (h.point_x (u := u) i).1
  have hy := (h.point_y (u := u) i).1
  rw [mem_s]
  unfold point
  split_ifs <;> simp only [show (V).L1 = m from rfl, show (V).L2 = m from rfl] <;> omega

theorem point_region (δ z : Fin 2) (q : Pair P m) (ht : t ∈ ivlt V (dep P m) q.2) :
    faceFoot (QG.Fc δ z) (point V δ z q.1) t ∈ (faceTile (QG.Fc δ z) q).region V := by
  rcases f2 δ with rfl | rfl <;> rcases f2 z with rfl | rfl
  · exact ⟨(h.point_y q.1).2, ht⟩
  · exact ⟨(h.point_y q.1).2, ht⟩
  · exact ⟨(h.point_x q.1).2, ht⟩
  · exact ⟨(h.point_x q.1).2, ht⟩

omit h in
theorem offset (d : Frame Q m b r) (l : ℕ) (hl : l < b+2) (x : ℤ) :
    x ≤ x + (l:ℤ) * m ∧ x + (l:ℤ) * m + m ≤ x + (((b+2)*m : ℕ) : ℤ) ∧
    (l ≠ 0 → x < x + (l:ℤ) * m) ∧
    (l ≠ b+1 → x + (l:ℤ) * m + m < x + (((b+2)*m : ℕ) : ℤ)) := by
  have hm := d.hm
  refine ⟨le_add_of_nonneg_right (by positivity), by linarith [within hm hl], ?_, ?_⟩
  · intro h0; exact lt_add_of_pos_right _ (by positivity)
  · intro h1
    have e := within hm (show l+1 < b+2 by omega)
    push_cast at e ⊢
    linarith

theorem point_edge (hu : u ∈ skin (b+2)) {δ z : Fin 2} (hf : Free b u (QG.Fc δ z))
    (i : Idx P m) : ¬ Q.bsite (point V δ z i) := by
  have hx := (h.point_x (u := u) i).1
  have hy := (h.point_y (u := u) i).1
  have hn : ¬Rim b u (QG.Fc δ z) := fun h => h.not_free hf
  have ax := offset d _ ((mem_skin.1 hu).1 0) Q.x1
  have ay := offset d _ ((mem_skin.1 hu).1 1) Q.x2
  simp only [cell] at hx hy
  rcases f2 δ with rfl | rfl <;> rcases f2 z with rfl | rfl <;>
    simp [Rim, QG.Fc, pos, axis] at hn <;>
    simp only [point, cell, d.x, d.y, Box.bsite, ↓reduceIte, one_ne_zero] <;> omega

end Law

namespace Frame
variable (d : Frame Q m b r)
theorem point_inj (δ z z' : Fin 2) (i j : Idx P m)
    (he : point (cell Q m d.hm r.y u) δ z i = point (cell Q m d.hm r.y u) δ z' j) : z = z' := by
  have hm : 16 ≤ m := by exact_mod_cast d.m16
  rcases f2 z with rfl | rfl <;> rcases f2 z' with rfl | rfl <;> first | rfl |
    (rcases f2 δ with rfl | rfl <;> simp [point, cell] at he <;> omega)

theorem nbr_point (q : Link b) (i : Idx P m) :
    nbr (point (cell Q m d.hm r.y (q.pt 0)) q.dir 0 i) (decide (q.dir = 0)) =
      point (cell Q m d.hm r.y (q.pt 1)) q.dir 1 i := by
  rcases f2 q.dir with he | he
  · have hx : q.right 0 = q.left 0 + 1 := by rw [Link.right, show q.dim = 0 by simp [Link.dim, he, dE], nx_s]
    have hy : q.right 1 = q.left 1 := nx_n (by simp [Link.dim, he, dE]) _
    simp [point, nbr, Link.pt, he, cell, midY, yp, hx, hy]
    ring
  · have hy : q.right 1 = q.left 1 + 1 := by rw [Link.right, show q.dim = 1 by simp [Link.dim, he, dE], nx_s]
    have hx : q.right 0 = q.left 0 := nx_n (by simp [Link.dim, he, dE]) _
    simp [point, nbr, Link.pt, he, cell, midX, xp, hx, hy]
    ring

end Frame
#print axioms Law.point_edge
#print axioms Frame.nbr_point
end FH.QG.SH.B
