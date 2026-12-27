/- A margin suffices to exclude prescribed actions. No lower bound
   on the width of a thin slab is necessary. -/
import FH.J24_Div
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


lemma wall {r : ℝ} (hl : Unrestricted 16 Q lam) (hq : Exact Q)
    (g : E.Inside V Q.s r) (h : 16 < r) (ht : 0 < E.dt) : Clean (box E V ht) lam := by
  intro a ha i s t
  obtain ⟨_,_,_,f,hf⟩ := hl a ha
  obtain ⟨⟨l1,u1⟩,l2,u2⟩ := mem_s.1 i
  have x1 : ((box E V ht).x1:ℝ) ≤ a.u.x.1 := by exact_mod_cast l1
  have x2 : ((box E V ht).x2:ℝ) ≤ a.u.x.2 := by exact_mod_cast l2
  have y1 : (a.u.x.1:ℝ) + 1 ≤ (box E V ht).x1 + (box E V ht).L1 := by
    exact_mod_cast (show a.u.x.1+1 ≤ (box E V ht).x1+(box E V ht).L1 by omega)
  have y2 : (a.u.x.2:ℝ) + 1 ≤ (box E V ht).x2 + (box E V ht).L2 := by
    exact_mod_cast (show a.u.x.2+1 ≤ (box E V ht).x2+(box E V ht).L2 by omega)
  simp only [box,Box.t1,Int.cast_add] at x1 x2 y1 y2 s t
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := g
  cases f <;> simp only [faceDepth,hq.x,hq.y,hq.t,hq.s1,hq.s2,hq.s3,Box.t1,
    Int.cast_zero,zero_add] at hf <;>
    linarith only [hf,h,x1,x2,y1,y2,a1,a2,a3,a4,a5,a6,s,t]

end FH.J24
#print axioms FH.J24.wall
