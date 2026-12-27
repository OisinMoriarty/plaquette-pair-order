/-
An aligned square column of height no more than its side. The reflection step either fits in one column or yields an exact cube followed by a shorter column.
-/
import FH.DT_MirrorWall
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}

open Partition
variable {m : ℕ} {z : State} {str q e A C d : ℝ}

def mark (x : ℝ) := ∃ i : ℤ, x = (b₀:ℝ) * i

theorem mark.add (h : mark s) (k : mark t) : mark (s+t) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,by push_cast; ring⟩

theorem mark.neg (h : mark s) : mark (-s) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i,by push_cast; ring⟩

theorem mark.sub (h : mark s) (k : mark t) : mark (s-t) := by simpa [sub_eq_add_neg] using h.add k.neg

theorem mark.whole (h : mark s) : ∃ j : ℤ, (j:ℝ) = s := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨(b₀:ℤ)*i,by push_cast; rfl⟩

structure Base (m : ℕ) (d : ℝ) (Q : Box) : Prop where
  grid : Q.OnLattice
  xy : Q.L1 = Q.L2
  width : (Q.L1:ℝ) = d
  side : Q.s = d
  large : 1 ≤ d
  small : d ≤ m
  cells : ∃ n : ℕ, 1 ≤ n ∧ d = (b₀:ℝ)*n
  corner : ∃ i k : ℤ, Q.x1 = b₀*i ∧ Q.x2 = b₀*k

structure Plate (m : ℕ) (d : ℝ) (Q : Box) : Prop extends Base m d Q where
  lo : mark Q.t0
  hi : mark Q.t1
  dur : Q.len ≤ d

theorem Base.marked (b : Base m d Q) : mark d := by
  obtain ⟨n,_,u⟩ := b.cells
  exact ⟨n,by push_cast; exact u⟩

theorem Base.w2 (b : Base m d Q) : (Q.L2:ℝ) = d := by rw [← b.xy,b.width]

theorem Base.vol (b : Base m d Q) : Q.vol = d^2 * Q.len := by
  rw [Box.vol,b.width,b.w2,sq]

theorem Base.sites (b : Base m d Q) : (Q.sites.card:ℝ) = d^2 := by
  have h : (Q.sites.card:ℝ) = (Q.L1:ℝ)*Q.L2 := by simp [Box.sites]
  rw [h,b.width,b.w2,sq]

theorem Plate.domain (p : Plate m d Q) (h : Q.len = d) : PieceDomain m Q := by
  obtain ⟨n,hn,u⟩ := p.cells
  obtain ⟨i,k,a,b⟩ := p.corner
  obtain ⟨j,c⟩ := p.lo
  exact Or.inr ⟨n,hn,⟨⟨p.grid,p.xy,by rw [p.width,p.side,sub_self,abs_zero]; positivity,
    h.trans p.side.symm⟩,p.side.trans u,p.width.trans u,i,k,j,a,b,c⟩,p.side.trans_le p.small⟩

theorem Base.twice (b : Base m d Q) : Base m d (Mirror.twice Q) :=
  ⟨b.grid,b.xy,b.width,b.side,b.large,b.small,b.cells,b.corner⟩

theorem Plate.dblLo (p : Plate m d Q) : mark (twice Q).t0 := by
  have u : (twice Q).t0 = Q.t0+Q.t0-Q.t1 := by simp [twice,Box.t1]
  rw [u]
  exact (p.lo.add p.lo).sub p.hi

theorem Plate.dblHi (p : Plate m d Q) : mark (twice Q).t1 := by rw [twice_end]; exact p.hi

theorem Base.seam (p : Base m d Q) (h : Q.len ≤ 2*d) (hs : Interior Q t)
    (h0 : 0 ≤ ε) : Temporal.cost hs ε ≤ 240*d^2*ε := by
  have h2 : d ≤ 2*d := by linarith [p.large]
  exact (cost_le hs h0 (p.large.trans h2) (p.width.trans_le h2) (p.w2.trans_le h2) h).trans
    (by exact le_of_eq (by ring))

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.Base.seam

