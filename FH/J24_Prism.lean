/- Use the same coordinate records for rectangular volumes and their
   faces. All six face readings use the positive-axis convention. -/
import FH.J24_Net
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


def box (E : Patch) (V : Box) (h : 0 < E.dt) : Box :=
  ⟨V.x1+E.x,V.x2+E.y,E.w,E.h,V.t0+E.t,E.dt,E.dt,V.ph,h⟩

def xl (E : Patch) := {E with dir := 0, w := 0}
def xr (E : Patch) := {E with dir := 0, x := E.x+E.w, w := 0}
def yl (E : Patch) := {E with dir := 1, h := 0}
def yr (E : Patch) := {E with dir := 1, y := E.y+E.h, h := 0}
def tl (E : Patch) := {E with dir := 2, dt := 0}
def tr (E : Patch) := {E with dir := 2, t := E.t+E.dt, dt := 0}

def face (P : Params) (V : Box) (lam : Record) (ℓ : List Ev) (E : Patch) :=
  E.flux P lam V ℓ

lemma count_rst (B : Box) (w : Word) :
    count B.sites (rst B.sites w) = count B.sites w := by
  refine Finset.sum_congr rfl fun x h => ?_
  simp [rst,h]

lemma upper (h : 0 < E.dt) (P : Params) (V : Box) (lam : Record) (ℓ : List Ev) :
    face P V lam ℓ (tr E) =
      (count (box E V h).sites (J10.read (box E V h) lam ℓ).whi : ℝ) -
        P.ν * (box E V h).sites.card := by
  simp only [face,Patch.flux,tr,if_true,J10.read,J10.Top,count_rst,Box.t1,box,add_assoc]
  rfl

lemma lower (h : 0 < E.dt) (P : Params) (V : Box) (lam : Record) (ℓ : List Ev) :
    face P V lam ℓ (tl E) =
      (count (box E V h).sites (J10.read (box E V h) lam ℓ).wlo : ℝ) -
        P.ν * (box E V h).sites.card := by
  simp only [face,Patch.flux,tl,if_true,J10.read,first,count_rst]
  rfl

end FH.J24
#print axioms FH.J24.upper
