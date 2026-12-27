/-
The two chosen lattice sites are neighbours even when neighbouring cells have different side lengths.
-/
import FH.C8_Windows
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}
open FH.QG.SH.B (InSlot Through event)
variable {i j : Entry k n F Fp} {t' : ℝ} {a : Action} {hk : 5 ≤ k}


def sk (hu : u ∈ skin n) := Classical.choose (ix_onto hu)
@[simp] theorem ix_sk (hu : u ∈ skin n) : ix n (sk hu) = u := Classical.choose_spec (ix_onto hu)
theorem sk_eq (hu : u ∈ skin n) (hy : y ∈ skin n) : sk hu = sk hy ↔ u = y := by
  rw [← (ix_inj n).eq_iff,ix_sk,ix_sk]
theorem some_sk (Q V : Box) (hk : 5 ≤ k) (hu : u ∈ skin (2^k)) :
    boxes Q V k hk (some (sk hu)) = cell Q V k u := by simp [boxes]
namespace Sites
variable (g : Fit c Q V k)
local notation "C" => (coreBox V k hk)
local notation "Wo" => (cell Q V k u)
include g

theorem away (hu : u ∈ skin (2^k)) (h : (Wo).t0 < t ∧ t < (Wo).t1) :
    t ∉ Sm3 (grid Q V k) := by
  obtain ⟨l,r⟩ := h
  have hv := (mem_skin.mp hu).1
  rw [(c0 Q V k u).2.2] at l
  rw [(g.ends hv).2.2.2] at r
  rintro ⟨i,⟨_,hi⟩,e⟩
  have : i < 2^k := hi
  have he : Z Q V k i = t := by simpa only [grid,mul_one] using e
  have m {i j : ℕ} (a : i ≤ j) (b : j ≤ 2^k) : Z Q V k i ≤ Z Q V k j := by
    rcases a.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (g.t_strict h b).le
  rcases le_or_gt i (u 2) with h'|h'
  · exact l.not_ge (he.symm.le.trans (m h' (hv 2).le))
  · exact r.not_ge ((m h' this.le).trans he.le)

theorem nbr_point (q : Link k) (i : Idx n) :
    nbr (point (cell Q V k (q.pt 0)) q.dir 0 i) (decide (q.dir = 0)) =
      point (cell Q V k (q.pt 1)) q.dir 1 i := by
  have ha : q.pt 0 = q.left := rfl
  have hb : q.pt 1 = q.right := rfl
  have he := g.ends (mem_skin.mp (q.skn 0)).1
  dsimp only at he
  rw [ha] at he
  rw [ha,hb]
  rcases f2 q.dir with h | h
  · have hx : q.right 0 = q.left 0 + 1 := by rw [Link.right, show q.dim = 0 by simp [Link.dim,h,dE],nx_s]
    have hy : q.right 1 = q.left 1 := nx_n (by simp [Link.dim,h,dE]) _
    have hm : midY (cell Q V k q.left) i = midY (cell Q V k q.right) i := by
      simp only [midY,yp,cell,Gd.bx,hy]
    simp [point,nbr,h,hm,he.1,(c0 Q V k q.right).1,hx]
  · have hy : q.right 1 = q.left 1 + 1 := by rw [Link.right, show q.dim = 1 by simp [Link.dim,h,dE],nx_s]
    have hx : q.right 0 = q.left 0 := nx_n (by simp [Link.dim,h,dE]) _
    have hm : midX (cell Q V k q.left) i = midX (cell Q V k q.right) i := by
      simp only [midX,xp,cell,Gd.bx,hx]
    simp [point,nbr,h,hm,he.2.1,(c0 Q V k q.right).2.1,hy]
end Sites
end Wall
end FH.C8
#print axioms FH.C8.Wall.Sites.nbr_point
