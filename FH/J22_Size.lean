/- Size and containment of one patch in physical coordinates. -/
import FH.J22_Contact
import FH.J22_Patch
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}



lemma time (h : Panel B T) :
    B.t0 ≤ tplane B T.j T.k2 ∧ tplane B T.j (T.k2+1) ≤ B.t1 ∧
    tplane B T.j (T.k2+1) - tplane B T.j T.k2 = T.width B := by
  have d := FH.Fin.halving_t B
  refine ⟨?_,?_,?_⟩
  · simpa [tplane] using ((d.zero T.j).symm.le.trans (d.monotone T.j (Nat.zero_le T.k2)))
  · simpa [tplane,Box.t1] using ((d.monotone T.j h.h2).trans_eq (d.last T.j))
  · unfold tplane Tile.width;rw [h.t];push_cast;ring

lemma sized (h : Panel B T) (V : Box) : ((rect B T).rel V).Sized (T.width B) := by
  obtain ⟨_,_,_,x1,x2⟩ := axis_x h h.h1
  obtain ⟨_,_,_,y1,y2⟩ := axis_y h h.h1
  obtain ⟨_,_,_,u1,u2⟩ := axis_y h h.h2
  have dt := (time h).2.2
  have w := h.width
  cases p : T.f <;> norm_num [rect,p,Rect.rel,Patch.Sized,dt] <;>
    (repeat' first | apply And.intro | intro _) <;> first | assumption | linarith only [w]

structure Within (A : Rect) (B : Box) : Prop where
  x : B.x1 ≤ A.x
  y : B.x2 ≤ A.y
  t : B.t0 ≤ A.t
  X : A.X ≤ B.x1+B.L1
  Y : A.Y ≤ B.x2+B.L2
  T : A.T ≤ B.t1
  ex : A.x ≤ A.X
  ey : A.y ≤ A.Y

lemma within (h : Contact W B T) : Within (rect B T) W := by
  obtain ⟨x,y,t,X,Y,t'⟩ := h.toContains
  obtain ⟨x1,x2,x3,-,-⟩ := axis_x h.panel h.panel.h1
  obtain ⟨y1,y2,y3,-,-⟩ := axis_y h.panel h.panel.h1
  obtain ⟨u1,u2,u3,-,-⟩ := axis_y h.panel h.panel.h2
  have w : B.t0 ≤ B.t1 := by unfold Box.t1;linarith [B.hlen]
  obtain ⟨d1,d2,_⟩ := time h.panel
  cases p : T.f <;> simp only [rect,p] <;> constructor <;> dsimp only <;>
    first | exact t | exact t' | omega | linarith only [w,t,t',d1,d2]

end FH.J22
#print axioms FH.J22.sized
#print axioms FH.J22.within
