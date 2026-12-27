/- Compare one time reading to the actual rectangular occupation,
   uniformly over the continuum of shifts. -/
import FH.J24_Read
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


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}


lemma time_mean (q : Sample P₀ c S Q a b lam C) (h : E.dir = 2)
    (p : 0 < N) (f : ∀ y ∈ phases, Diff S b Q lam k cp o E (st E N y) X) :
    Near S b Q lam k cp o E (fun V => box (push E N) V p) N X := by
  refine (mean q (moving S.P E lam Q k cp o N h) f).mono ?_ le_rfl
  intro i t ht
  let V := plot Q k cp o i t
  refine J11.hist_mono fun ℓ => ?_
  dsimp only
  rw [h]
  refine (temporal S.P (box (push E N) V p) lam ℓ (face S.P V lam ℓ E)).trans ?_
  refine lintegral_mono fun y => le_of_eq ?_
  rw [gap,time_face _ _ _ _ _ (show (st E N y).dir = 2 from rfl)]
  simp only [st,tr,wt,box,push,add_assoc]
  rfl

end FH.J24
#print axioms FH.J24.time_mean
