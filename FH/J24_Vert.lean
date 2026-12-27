/- The second spatial axis. -/
import FH.J24_Interior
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


lemma vertical_read (h : 0 < E.dt) (V : Box) (n : ℕ) (nt : e.1 ≠ V.t0 + E.t) :
    take (box (wy E (n+1)) V h) 1 e = ∑ j ∈ Finset.range n, (sy E j).move V e := by
  rcases e with ⟨t,p⟩
  change t ≠ _ at nt
  cases p with
  | pin => simp [take,FH.BR.mvE,Patch.move]
  | move x hor a b a' b' =>
    cases hor
    swap
    · simp [take,FH.BR.mvE,Patch.move,sy,yr,unit]
    have ht : V.t0 + E.t < t ↔ V.t0 + E.t ≤ t :=
      ⟨fun p => p.le,fun p => lt_of_le_of_ne p nt.symm⟩
    by_cases lo : V.t0 + E.t ≤ t
    swap
    · simp [take,inP,box,wy,ht,lo,Patch.move,sy,yr]
    by_cases hi : t < V.t0+E.t+E.dt
    swap
    · simp [take,inP,box,Box.t1,wy,hi,Patch.move,sy,yr]
    let p := V.t0+E.t ≤ t ∧ t < V.t0+E.t+E.dt ∧
      V.x1+E.x ≤ x.1 ∧ x.1 < V.x1+E.x+E.w
    refine Eq.trans ?_ ((slice n (((a.n-a'.n):ℤ):ℝ) p x.2 (V.x2+E.y)).trans ?_)
    · simp [take,inP,FH.BR.mvE,FreeEvent.units,FH.nbr,unit,box,wy,Box.sites,Box.t1,p,ht,lo,hi]
      congr 1
      apply propext
      omega
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sy,yr,wy,Patch.move,p,lo,hi]
    congr 1
    apply propext
    omega

end FH.J24
#print axioms FH.J24.vertical_read
