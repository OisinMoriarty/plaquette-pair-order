import FH.CT_Spatial
import FH.CT_Family
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

structure Tile (d J L : ℕ) where
  s : Axis d L
  t : Axis J L
  even : Even s.o

open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


def shift (A : Tile d J L) (B : Tile e K L) : Site := (A.s.off B.s,A.s.off B.s)

lemma parity (A : Tile d J L) (B : Tile e K L) :
    Even (A.shift B).1 ∧ Even (A.shift B).2 :=
  ⟨B.even.sub A.even,B.even.sub A.even⟩

def gate (A : Tile d J L) (B : Tile e K L) : Gate d J e K where
  xy := Axis.route (d:=d) (e:=e) A.s B.s
  yx := Axis.route (d:=e) (e:=d) B.s A.s
  inv := rfl
  sorted := Axis.sorted (d:=d) (e:=e) A.s B.s
  clk := A.t.frame B.t
  k := A.t.off B.t
  time _ h := Axis.cast B.t (Axis.mem.1 h)
  int j h := by
    have h₁ : A.t.Pad j.val := Axis.mem.1 h
    have := h₁.range; omega
  int' j h := by
    have h₁ : B.t.Pad j.val := Axis.mem.1 h
    have := h₁.range; omega

lemma gate_rev (A : Tile d J L) (B : Tile e K L) : (A.gate B).rev = B.gate A := by
  unfold gate Gate.rev
  simp only [Axis.off_neg A.t B.t]
  rfl

lemma spare (A : Tile d J L) (B : Tile e K L) : (A.gate B).Spare := by
  refine ⟨fun _ => rfl,fun j => ?_,fun j h => ?_,fun j h => ?_⟩
  · change tj J ((j.val:ℤ)+B.t.off A.t) = tj J ((j.val:ℤ)-A.t.off B.t)
    rw [Axis.off_neg A.t B.t,sub_eq_add_neg]
  · have h₁ : A.t.Pad j.val := Axis.mem.1 h
    have := h₁.range; omega
  · have h₁ : B.t.Pad j.val := Axis.mem.1 h
    have := h₁.range; omega

def standard (hl : 16 ≤ L) (hs : 20 * L ≤ d) (ht : 20 * L ≤ J) : Tile d J L where
  s := ⟨2*((d:ℤ)/8),hl,by omega,by omega⟩
  t := ⟨(J:ℤ)/4,hl,by omega,by omega⟩
  even := even_two_mul _

end Tile
#print axioms Tile.gate
#print axioms Tile.gate_rev
#print axioms Tile.standard
end FH.CT
