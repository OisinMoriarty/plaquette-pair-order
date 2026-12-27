/- Subadditive debt for spatially adjacent translated strips. -/
import FH.J30_Debt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J30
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

open FH.J23 (Frame)
variable {η σ : ℝ}


def due (P : Params) (E : Patch) (i₀ : Fin 3) (η r : ℝ)
    (lam : Record) (V : Box) (ℓ : List Ev) :=
  er (debt η (size E i₀) r (face P V lam ℓ E))

def Charged (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (k cp : ℕ) (o : Site) (E : Patch) (i₀ : Fin 3) (η r X : ℝ) : Prop :=
  J12.Cost S b Q lam (fun u t => due S.P E i₀ η r lam (plot Q k cp o u t)) (er X)

lemma due_meas (P : Params) (E : Patch) (i₀ : Fin 3) (η r : ℝ) (lam : Record) (V : Box) :
    Meas (due P E i₀ η r lam V) :=
  face_meas P E V lam (fun x => er (debt η (size E i₀) r x))

lemma Charged.mono (h : Charged S b Q lam k cp o E i₀ η r X) (l : X ≤ D₀) :
    Charged S b Q lam k cp o E i₀ η r D₀ :=
  J12.Cost.mono h (fun _ _ _ => le_rfl) (ENNReal.ofReal_le_ofReal l)

lemma join (hs : FH.KQ.Sup S Φ) (h : (m:ℝ) ≤ size E i₀) (v : i₀ ≠ E.dir)
    (a : 0 ≤ X) (b₁ : 0 ≤ D₀)
    (x : Charged S b Q lam k cp o (left E i₀ m) i₀ η r X)
    (y : Charged S b Q lam k cp o (right E i₀ m) i₀ η r D₀) :
    Charged S b Q lam k cp o E i₀ η r (X+D₀) := by
  refine (J12.Cost.add x y hs (fun _ _ _ => due_meas _ _ _ _ _ _ _)).mono ?_ ?_
  · intro u t _
    refine J11.hist_mono fun ℓ => ?_
    dsimp only [due]
    rw [parts h v,← ENNReal.ofReal_add (debt_nn ..) (debt_nn ..)]
    apply ENNReal.ofReal_le_ofReal
    convert debt_add η (size (left E i₀ m) i₀) (size (right E i₀ m) i₀) r
      (face S.P (plot Q k cp o u t) lam ℓ (left E i₀ m))
      (face S.P (plot Q k cp o u t) lam ℓ (right E i₀ m)) using 2
    simp [left_size,right_size h]
  · rw [ENNReal.ofReal_add a b₁]

end FH.J30
#print axioms FH.J30.join
