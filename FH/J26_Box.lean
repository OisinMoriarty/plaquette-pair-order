/- The volume associated to a patch fits the concentration test. -/
import FH.J26_Test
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


lemma Setup.inB (e : Setup Q k cp o E r n)
    (hq : Exact Q) (p : 0 < X) (hm : X ≤ floorSize Q.s k / 4)
    (hl : X ≤ (n:ℝ)/2) (u : Draw Q.s k cp) (ht : t ∈ phases) :
    FHGR.InB Q (e.test (plot Q k cp o u t)) X := by
  obtain ⟨l₁,h₁,l₂,h₂,l₃,h₃⟩ := e.place u ht
  have a := e.low 0
  have b := e.low 1
  have c := e.low 2
  change _ ≤ ((testPatch E n).w:ℝ) at a
  change _ ≤ ((testPatch E n).h:ℝ) at b
  change _ ≤ (testPatch E n).dt at c
  refine ⟨p,?_,?_,?_,?_,?_,?_,hl.trans a,hl.trans b,hl.trans c⟩ <;>
    simp only [test,box,Box.t1,hq.s1,hq.s2,hq.s3,hq.x,hq.y,hq.t,
       Int.cast_add,Int.cast_zero] <;>
    linarith

end FH.J26
#print axioms FH.J26.Setup.inB
