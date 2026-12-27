/- The two transverse pairs control the change of flux in the
   distinguished direction. -/
import FH.J26_Axis
import FH.J24_Wall
import FH.J24_Read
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


lemma cycle (i₀ : Fin 3) (h : 0 < E.dt)
    (cl : Clean (box E V h) lam) (nt : J22.Starts (box E V h) ℓ)
    (ok : Allowed Q (box E V h) lam ℓ) (P : Params) :
    let F := face P V lam ℓ
    let w := fun i => F (side E i false) - F (side E i true)
    w i₀ + (w (i₀+1) + w (i₀+2)) = 0 := by
  have u := J24.div h cl nt ok P
  dsimp only at u ⊢
  fin_cases i₀
  · exact (add_assoc _ _ _).symm.trans u
  · let F := face P V lam ℓ
    change F (yl E) - F (yr E) + ((F (tl E) - F (tr E)) + (F (xl E) - F (xr E))) = _
    dsimp only [F]
    linarith
  · exact (add_comm _ _).trans u

lemma transverse (i₀ : Fin 3) (h : 0 < E.dt)
    (cl : Clean (box E V h) lam) (nt : J22.Starts (box E V h) ℓ)
    (ok : Allowed Q (box E V h) lam ℓ) (P : Params) :
    let g := fun i => gap P (side E i false) (side E i true) lam V ℓ
    g i₀ ≤ g (i₀+1) + g (i₀+2) := by
  have a := cycle i₀ h cl nt ok P
  dsimp only [gap] at a ⊢
  rw [eq_neg_of_add_eq_zero_left a,abs_neg,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

end FH.J26
#print axioms FH.J26.transverse
