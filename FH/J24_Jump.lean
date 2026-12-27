/- Contributions of one ordinary move to the net flux. -/
import FH.J24_Prism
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


set_option maxHeartbeats 500000 in
lemma jump (h : 0 < E.dt) (V : Box)
    (nt : e.1 ≠ V.t0+E.t) (ok : e.2.ok Q.sites) :
    (sumDn (hv1 (box E V h) e) : ℝ) =
      (xl E).move V e - (xr E).move V e + ((yl E).move V e - (yr E).move V e) := by
  rcases e with ⟨t,p⟩
  change t ≠ _ at nt
  cases p with
  | pin => simp [sumDn,hv1,Patch.move]
  | move x hor a b a' b' =>
    have m := DT.ord_cons ok.2.2
    have ht : V.t0+E.t < t ↔ V.t0+E.t ≤ t :=
      ⟨fun p => p.le,fun p => lt_of_le_of_ne p nt.symm⟩
    by_cases u : V.t0 + E.t ≤ t
    swap
    · cases hor <;> simp [sumDn,hv1,Patch.move,xl,xr,yl,yr,box,ht,u]
    by_cases v : t < V.t0 + E.t + E.dt
    swap
    · cases hor <;> simp [sumDn,hv1,Patch.move,xl,xr,yl,yr,box,Box.t1,ht,u,v]
    cases hor <;> simp [hv1,Patch.move,xl,xr,yl,yr,box,Box.t1,ht,u,v,FH.nbr,
      Box.sites] <;> split_ifs <;> simp [sumDn,Unit1.dn] <;> norm_cast <;> try omega

end FH.J24
#print axioms FH.J24.jump
