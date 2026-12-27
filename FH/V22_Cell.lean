/- Indexing agrees with [0,1)^3 after normalizing and dropping the rounding error. -/
import FH.V22_Width
import FH.V22_Time
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

variable {i : Ix}
def cells (n : ℕ) : Finset Ix :=
  Finset.range (n+1) ×ˢ (Finset.range (n+1) ×ˢ Finset.range (n+1))

def inside (n : ℕ) (i : Ix) := i.1 < n ∧ i.2.1 < n

def cell (Q : Box) (d : ℝ) (n : ℕ) (i : Ix) : Box :=
  let p := Lof d
  let x := zleft Q.x1 p i.1
  let y := zleft Q.x2 p i.2.1
  ⟨x,y,zwidth Q.L1 p n i.1,zwidth Q.L2 p n i.2.1,left Q.t0 d i.2.2,
    if 0 < d then d else 1,d,⟨(x,y),false,false,false⟩,
      by split <;> [assumption;exact one_pos]⟩

theorem cell_cube (h : 0 < d) (hi : inside n i) :
    (cell Q d n i).IsCube := by
  have a : b₀ ∣ Lof d := dvd_mul_right _ _
  have b : |(Lof d:ℝ) - d| ≤ b₀/2 := by norm_num [b₀];exact FH.Lof_near h.le
  simp only [Box.IsCube,Box.OnLattice,cell,zwidth,if_neg hi.1.ne,if_neg hi.2.ne,
    sub_self,dvd_zero,if_pos h,a,b,and_self]

structure Fits (Q : Box) (d : ℝ) (n : ℕ) : Prop where
  cube : Q.IsCube
  exactSide : (n+1:ℝ) * d = Q.s
  size : room d n

namespace Fits
variable (h : Fits Q d n)
include h

theorem near : |(Q.L1:ℝ) - (n+1:ℝ)*d| ≤ 128 := by
  rw [h.exactSide]
  have a := h.cube.2.2.1; norm_num [b₀] at a;exact a

theorem block (i : Ix) : Block {cell Q d n i with s:=3*d/4} (3*d/4) := by
  have a := width_ok h.size h.near i.1
  have b := width_ok h.size (show |(Q.L2:ℝ) - (n+1:ℝ)*d| ≤ 128 by
    rw [← h.cube.2.1];exact h.near) i.2.1
  have t : (cell Q d n i).len = d := if_pos h.size.pos
  have l : 3*d/4 ≤ (cell Q d n i).len := by linarith [h.size.pos]
  have u : (cell Q d n i).len < 2*(3*d/4) := by linarith [h.size.pos]
  exact ⟨⟨a.1,b.1,l⟩,⟨a.2,b.2,u⟩,rfl,rfl⟩

end Fits
#print axioms cell_cube
#print axioms Fits.block
end FH.V22
