/- Add the costs of adjacent patches. -/
import FH.J25_Move
import FH.J25_Plane
import FH.J25_Paid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J25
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


lemma parts (h : (m:ℝ) ≤ size E i₀) (v : i₀ ≠ E.dir)
    (P : Params) (V : Box) (lam : Record) (ℓ : List Ev) :
    face P V lam ℓ E = face P V lam ℓ (left E i₀ m) + face P V lam ℓ (right E i₀ m) := by
  by_cases he : E.dir = 2
  · exact sites_sum h v he P V lam ℓ
  simp only [face,Patch.flux,left_dir,right_dir,if_neg he]
  induction ℓ with
  | nil => simp
  | cons e ℓ ih =>
    simp only [List.map_cons,List.sum_cons,move_add h v V e,ih]
    ring

lemma Paid.mono (x : Paid S b Q lam k cp o E X) (le : X ≤ D₀) :
    Paid S b Q lam k cp o E D₀ :=
  J12.Cost.mono x (fun _ _ _ => le_rfl) (ENNReal.ofReal_le_ofReal le)

lemma merge (hs : FH.KQ.Sup S Φ) (h : (m:ℝ) ≤ size E i₀) (v : i₀ ≠ E.dir)
    (a : 0 ≤ X) (b₁ : 0 ≤ D₀)
    (x : Paid S b Q lam k cp o (left E i₀ m) X)
    (y : Paid S b Q lam k cp o (right E i₀ m) D₀) :
    Paid S b Q lam k cp o E (X+D₀) := by
  refine (J12.Cost.add x y hs (fun _ _ _ => price_meas _ _ _ _)).mono ?_ ?_
  · intro i t _
    refine J11.hist_mono fun ℓ => ?_
    dsimp only [price]
    rw [parts h v,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  · rw [ENNReal.ofReal_add a b₁]

end FH.J25
#print axioms FH.J25.merge
