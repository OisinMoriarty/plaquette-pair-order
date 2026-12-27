/- The canonical normal crossing of the contact cube is a half-action
   of the actual core whenever it lies in the tangential interval. -/
import FH.J22_Inside
import FH.J21_Hit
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


variable {x : Site} {hor : Bool} {a₁ a₂ a₃ a₄ : Letter} {t : ℝ}

def Gate (E : Rect) (x : Site) (hor : Bool) : Prop :=
  if hor then E.dir = 0 ∧ x.1+1 = E.x ∧ x.2 ∈ Finset.Ico E.y E.Y
  else E.dir = 1 ∧ x.2+1 = E.y ∧ x.1 ∈ Finset.Ico E.x E.X

def Foot (B : Box) (T : Tile) (f : Face) (x : Site) (t : ℝ) :=
  f = T.f ∧ faceFoot f x t ∈ T.region B

def outer (W B : Box) (T : Tile) (x : Site) (hor : Bool) (t : ℝ) :=
  (x ∈ W.sites ∧ nbr x hor ∉ W.sites ∧
   Foot B T (if hor then .x1hi else .x2hi) x t) ∨
  (x ∉ W.sites ∧ nbr x hor ∈ W.sites ∧
   Foot B T (if hor then .x1lo else .x2lo) (nbr x hor) t)

lemma hit_outer (g : W.t0 < t ∧ t < W.t1) :
    J21.hit W (B,T) (t,.move x hor a₁ a₂ a₃ a₄) ↔ outer W B T x hor t := by
  by_cases u : x ∈ W.sites <;> by_cases v : nbr x hor ∈ W.sites <;>
    simp [J21.hit,hv1,g,u,v,outer,Foot,J15.touches]

lemma gate (h : Contact W B T) (z : t ∈ ivlt B T.j T.k2) (x : Site) (hor : Bool) :
    outer W B T x hor t ↔ Gate (rect B T) x hor := by
  obtain ⟨p,q,_,u,v,_⟩ := h.toContains
  obtain ⟨x1,x2,x3,-,-⟩ := axis_x h.panel h.panel.h1
  obtain ⟨y1,y2,y3,-,-⟩ := axis_y h.panel h.panel.h1
  simp only [px,py] at x1 x2 x3 y1 y2 y3
  have e := h.edge
  cases hor <;> cases f : T.f <;> simp only [On,f] at e <;>
    simp [outer,Foot,Gate,rect,f,faceFoot,Tile.region,ivl1,ivl2,px,py,z,Box.sites,nbr] <;>
    omega

end FH.J22
#print axioms FH.J22.gate
