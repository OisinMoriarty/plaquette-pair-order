/- Choose the thickened volume that counts exactly n planes. In time
   its bottom is displaced by one, in space its width is n + 1. -/
import FH.J26_Clear
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J26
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


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}


def testPatch (E : Patch) (n : ℕ) :=
  ![wx E (n+1),wy E (n+1),push E n] E.dir

lemma Setup.positive (e : Setup Q k cp o E r n) : 0 < (testPatch E n).dt := by
  have nx : 0 < (n:ℝ) := by exact_mod_cast e.npos
  by_cases h : E.dir = 2
  · simp [testPatch,h,push,nx]
  have z := e.time h
  unfold testPatch
  generalize E.dir = i
  fin_cases i <;> first | exact nx | exact z

def Setup.test (e : Setup Q k cp o E r n) (V : Box) := box (testPatch E n) V e.positive

lemma Setup.test_x (e : Setup Q k cp o E r n) (u : E.dir = 0) :
    e.test = (fun V => box (wx E (n+1)) V (e.time (by simp [u]))) := by
  funext V
  simp [test,testPatch,box,u]

lemma Setup.test_y (e : Setup Q k cp o E r n) (u : E.dir = 1) :
    e.test = (fun V => box (wy E (n+1)) V (e.time (by simp [u]))) := by
  funext V
  simp [test,testPatch,box,u]

lemma Setup.test_t (e : Setup Q k cp o E r n) (u : E.dir = 2) :
    e.test = (fun V => box (push E n) V (show 0 < (n:ℝ) by exact_mod_cast e.npos)) := by
  funext V
  simp [test,testPatch,box,u]

lemma Setup.place (e : Setup Q k cp o E r n) (u : Draw Q.s k cp) (ht : t ∈ phases) :
    (testPatch E n).Inside (plot Q k cp o u t) Q.s (floorSize Q.s k/4) := by
  have hd := e.inside (m:=n+1) (d:=(n:ℝ)+1) (fun _ => by push_cast; rfl) le_rfl u t ht
  unfold testPatch
  unfold wide at hd
  generalize E.dir = i at hd ⊢
  fin_cases i
  · exact hd
  · exact hd
  · simp [Patch.Inside,wt,push] at hd ⊢
    obtain ⟨a,b,c,d,f,g⟩ := hd
    repeat' first | constructor | linarith

lemma Setup.low (e : Setup Q k cp o E r n) (i : Fin 3) : (n:ℝ)/2 ≤ size (testPatch E n) i := by
  have x := e.sized
  obtain ⟨p,u,v,w⟩ := x
  have f := e.span
  unfold testPatch
  generalize E.dir = j at u v w ⊢
  fin_cases i <;> fin_cases j <;> simp [wx,wy,push,size] at u v w ⊢ <;> linarith

end FH.J26
#print axioms FH.J26.Setup.place
#print axioms FH.J26.Setup.low
