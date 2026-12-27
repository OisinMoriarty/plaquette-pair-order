/- Target for the open checkerboard estimate over translations.
   This is an interface, with no assertion that it has been proved. -/
import FH.J23_Draw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


def frozen (E : Patch) (V : Box) (lam : Record) (ℓ : List Ev) : ℝ≥0∞ :=
  FH.HX.Sh.ind (¬ Mobile (E.sites V) (wordAt lam.wlo (J10.parent lam ℓ) (V.t0+E.t)))

def Ice (S : State) (Q : Box) (a : ℝ) (b : V3_D) (lam : Record)
    (k cp : ℕ) (U : ℝ) :=
  ∀ r (o : Site) (E : Patch), E.dir = 2 → E.dt = 0 → 1 ≤ r → r ≤ Q.s → E.Sized r →
    (∀ u : Draw Q.s k cp, ∀ t ∈ phases, E.Inside (plot Q k cp o u t) Q.s (floorSize Q.s k)) →
    J12.Cost S b Q lam (fun u t ℓ =>
      frozen E (plot Q k cp o u t) lam ℓ)
      (er (U * Q.s^(3*S.P.σ) * (a^2 + r^(S.P.σ-1))))

end FH.J23
#print axioms FH.J23.Ice
