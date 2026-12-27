/- A spatial score on a width N+1 box reads exactly N consecutive
   translated bond planes. Both endpoints must be inside the box. -/
import FH.J24_Axis
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


def wx (E : Patch) (n : ℕ) := {E with w := n}
def wy (E : Patch) (n : ℕ) := {E with h := n}
def wt (E : Patch) (r : ℝ) := {E with dt := r}
def sx (E : Patch) (j : ℕ) := xr (wx E (j+1))
def sy (E : Patch) (j : ℕ) := yr (wy E (j+1))

lemma slice (n : ℕ) (z : ℝ) (p : Prop) (x L : ℤ) :
    (if p ∧ L ≤ x ∧ x < L+n then z else 0) =
    ∑ i ∈ Finset.range n, if p ∧ x = L+i then z else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    by_cases hp : p
    · simp only [hp,true_and]
      split_ifs <;> first | omega | ring
    · simp [hp]

def take (B : Box) (u : Fin 3) (e : Ev) :=
  if inP B e.1 e.2 then FH.BR.mvE (unit u) e.2 else 0

lemma spatial_read (h : 0 < E.dt) (V : Box) (n : ℕ) (nt : e.1 ≠ V.t0 + E.t) :
    take (box (wx E (n+1)) V h) 0 e = ∑ j ∈ Finset.range n, (sx E j).move V e := by
  rcases e with ⟨t,p⟩
  change t ≠ _ at nt
  cases p with
  | pin => simp [take,FH.BR.mvE,Patch.move]
  | move x hor a b a' b' =>
    cases hor
    · simp [take,FH.BR.mvE,Patch.move,sx,xr,unit]
    have ht : V.t0 + E.t < t ↔ V.t0 + E.t ≤ t :=
      ⟨fun p => p.le,fun p => lt_of_le_of_ne p nt.symm⟩
    by_cases lo : V.t0 + E.t ≤ t
    swap
    · simp [take,inP,box,wx,ht,lo,Patch.move,sx,xr]
    by_cases hi : t < V.t0+E.t+E.dt
    swap
    · simp [take,inP,box,Box.t1,wx,hi,Patch.move,sx,xr]
    let p := V.t0+E.t ≤ t ∧ t < V.t0+E.t+E.dt ∧
      V.x2+E.y ≤ x.2 ∧ x.2 < V.x2+E.y+E.h
    refine Eq.trans ?_ ((slice n (((a.n-a'.n):ℤ):ℝ) p x.1 (V.x1+E.x)).trans ?_)
    · simp [take,inP,FH.BR.mvE,FreeEvent.units,FH.nbr,unit,box,wx,Box.sites,Box.t1,p,ht,lo,hi]
      congr 1
      apply propext
      omega
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sx,xr,wx,Patch.move,p,lo,hi]
    congr 1
    apply propext
    omega

end FH.J24
#print axioms FH.J24.spatial_read
