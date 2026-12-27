/- Signed registration simultaneously for every prefix or suffix in
   Test 6, on the same set of full measure. -/
import FH.J22_Signed
import FH.J22_Temporal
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



def Starts (W : Box) (ℓ : List Ev) := ∀ y ∈ ℓ, y.1 ≠ W.t0

def seg (E : Patch) (V : Box) (ℓ : List Ev) (g : ℝ → Prop) [DecidablePred g] :=
  (ℓ.map fun y => if g y.1 then E.move V y else 0).sum

lemma segment (h : Contact W B T) (u : T.f.temporal = false)
    (nt : Starts W ℓ) (ok : Moves Q ℓ) (V : Box) (lam : Record)
    (g : ℝ → Prop) [DecidablePred g] :
    -(sumDn ((onTile B (J10.read W lam ℓ) T).filter fun a => decide (g a.t)):ℝ) =
      sgn T.f * seg ((rect B T).rel V) V ℓ g := by
  simp only [seg,onTile,J10.read,hv]
  induction ℓ with
  | nil => simp [sumDn]
  | cons e l ih =>
    have r := ih (fun y m => nt y (List.mem_cons_of_mem e m))
      (fun y m => ok y (List.mem_cons_of_mem e m))
    have q := tick h u (nt e List.mem_cons_self) (ok e List.mem_cons_self).1 V g
    rw [one] at q
    rw [List.flatMap_cons,List.filter_append,List.filter_append,List.map_cons,
      List.sum_cons,mul_add,← r,← q]
    simp only [sumDn,List.map_append,List.sum_append,Int.cast_add,neg_add]

lemma spatial (h : Contact W B T) (u : T.f.temporal = false)
    (nt : Starts W ℓ) (ok : Moves Q ℓ) (V : Box) (P : Params) (lam : Record) :
    flux P B (J10.read W lam ℓ) T =
      sgn T.f * ((rect B T).rel V).flux P lam V ℓ := by
  have m := segment h u nt ok V lam (fun _ => True)
  simp only [seg,if_true,decide_true,List.filter_true] at m
  have z : ((rect B T).rel V).dir ≠ 2 := by
    cases f : T.f <;> simp [Face.temporal,f] at u <;> simp [Rect.rel,rect,f]
  rw [Patch.flux,if_neg z,← m]
  cases f : T.f <;> simp [Face.temporal,f] at u <;> simp [flux,f]

end FH.J22
#print axioms FH.J22.segment
#print axioms FH.J22.spatial
