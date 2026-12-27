/- Patches use positive normals. A lower side flips sign when
   compared with the outward flux. -/
import FH.J22_Axis
import FH.J22_Shift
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



def sgn : Face → ℝ
  | .x1lo | .x2lo | .tlo => -1
  | _ => 1

def dir : Face → Fin 3
  | .x1lo | .x1hi => 0
  | .x2lo | .x2hi => 1
  | _ => 2

structure Rect where
  dir : Fin 3
  x : ℤ
  y : ℤ
  t : ℝ
  X : ℤ
  Y : ℤ
  T : ℝ

def Rect.rel (A : Rect) (V : Box) : Patch :=
  ⟨A.dir,A.x-V.x1,A.y-V.x2,A.t-V.t0,(A.X-A.x).toNat,(A.Y-A.y).toNat,A.T-A.t⟩

def rect (B : Box) (T : Tile) : Rect :=
  let x := px B T.j T.k1
  let X := px B T.j (T.k1+1)
  let y := py B T.j T.k1
  let Y := py B T.j (T.k1+1)
  let t := tplane B T.j T.k2
  let u := tplane B T.j (T.k2+1)
  let y' := py B T.j T.k2
  let Y' := py B T.j (T.k2+1)
  match T.f with
  | .x1lo => ⟨0,B.x1,y,t,B.x1,Y,u⟩
  | .x1hi => ⟨0,B.x1+B.L1,y,t,B.x1+B.L1,Y,u⟩
  | .x2lo => ⟨1,x,B.x2,t,X,B.x2,u⟩
  | .x2hi => ⟨1,x,B.x2+B.L2,t,X,B.x2+B.L2,u⟩
  | .tlo => ⟨2,x,y',B.t0,X,Y',B.t0⟩
  | .thi => ⟨2,x,y',B.t1,X,Y',B.t1⟩

def pinned (Q : Box) (k i j l : ℕ) (T : Tile) :=
  (rect (subBox (origin Q) k i j l) T).rel (origin Q)

lemma off_t {u : Draw Q.s k cp} :
    let V := plot Q k cp o u θ
    (subBox V k i j l).t0 = V.t0 + (subBox (origin Q) k i j l).t0 ∧
    (subBox V k i j l).t1 = V.t0 + (subBox (origin Q) k i j l).t1 := by
  simp [plot,origin,subBox,tplane,Box.t1,add_assoc]

lemma pinned_eq (i j l : ℕ) (T : Tile) (u : Draw Q.s k cp) (o : Site) (θ : ℝ) :
    let V := plot Q k cp o u θ
    (rect (subBox V k i j l) T).rel V = pinned Q k i j l T := by
  have xo : (origin Q).x1 = 0 := rfl
  have yo : (origin Q).x2 = 0 := rfl
  have to' : (origin Q).t0 = 0 := rfl
  cases h : T.f <;>
    simp only [pinned,rect,h,Rect.rel,shift_x,shift_y,shift_t,off_x,off_y,off_t,xo,yo,to'] <;>
    congr 1 <;> simp [add_assoc]

end FH.J22
#print axioms FH.J22.pinned_eq
