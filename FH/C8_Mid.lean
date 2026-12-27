/-
The cells that meet a core face are interior cells of the undeformed grid. This includes the outside neighbour as well as the inside one.
-/
import FH.C8_Inside
import FH.SH_BTree
import FH.SH_BRim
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
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}


def Mid (k : ℕ) (u : N3) := ∀ i, 0 < u i ∧ u i + 1 < 2 ^ k
def sub (V : Box) (k : ℕ) (u : N3) := subBox V k (u 0) (u 1) (u 2)

theorem Mid.lt (h : Mid k u) (i) : u i < 2 ^ k := Nat.lt_of_succ_lt (h i).2

theorem Mid.box (h : Mid k u) (Q V : Box) :
    cell Q V k u = sub V k u := by
  have n := V.hlen
  have e : tplane V k (u 2 + 1) - tplane V k (u 2) = V.len / 2 ^ k := by
    unfold tplane;push_cast; ring
  have p : 0 < V.len / 2 ^ k := by positivity
  simp only [cell,grid,Gd.bx,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,
    X,Y,Z,warp_in _ _ _ (h 0).1 (h.lt _),warp_in _ _ _ (h 1).1 (h.lt _),
    warp_in _ _ _ (h 2).1 (h.lt _),warp_in _ _ _ (Nat.succ_pos _) (h 0).2,
    warp_in _ _ _ (Nat.succ_pos _) (h 1).2,warp_in _ _ _ (Nat.succ_pos _) (h 2).2,
    e,if_pos p,sub,subBox,size,pxv,pyv,QG.SH.B.xp,QG.SH.B.yp]

theorem Mid.sub_inj (g : Fit c Q V k) (hu : Mid k u) (hy : Mid k y)
    (h : sub V k u = sub V k y) : u = y := by
  rw [← hu.box Q,← hy.box Q] at h
  have h1 := congrArg Box.x1 h
  have h2 := congrArg Box.x2 h
  have h3 := congrArg Box.t0 h
  have z : ∀ i, (grid Q V k).P i (u i * (grid Q V k).R) =
      (grid Q V k).P i (y i * (grid Q V k).R) := by
    intro i
    fin_cases i
    · exact congrArg (Int.cast : ℤ → ℝ) h1
    · exact congrArg (Int.cast : ℤ → ℝ) h2
    · exact h3
  funext i
  rcases lt_trichotomy (u i) (y i) with hlt|e|hgt
  · exact False.elim ((g.ok.lt i hlt (hy.lt i).le).ne (z i))
  · exact e
  · exact False.elim ((g.ok.lt i hgt (hu.lt i).le).ne (z i).symm)

theorem Mid.ends (hu : Mid k u) (g : Fit c Q V k) :
    let W := sub V k u
    W.x1 + W.L1 = pxv V k (u 0+1) ∧ W.x2 + W.L2 = pyv V k (u 1+1) ∧
    W.t1 = tplane V k (u 2+1) := by
  obtain ⟨x,y,_,t⟩ := g.ends hu.lt
  rw [hu.box Q V,X,warp_in _ _ _ (Nat.succ_pos _) (hu 0).2] at x
  rw [hu.box Q V,Y,warp_in _ _ _ (Nat.succ_pos _) (hu 1).2] at y
  rw [hu.box Q V,Z,warp_in _ _ _ (Nat.succ_pos _) (hu 2).2] at t
  exact ⟨x,y,t⟩

theorem Mid.lat (hu : Mid k u) (g : Mesh P c Q V k) : (sub V k u).OnLattice := by
  rw [← hu.box Q]
  exact (g.small hu.lt).lat

end FH.C8
#print axioms FH.C8.Mid.sub_inj
