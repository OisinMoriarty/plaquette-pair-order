/- Intersect the three eventual concentration events before choosing
   the near-maximizing wall or its placement. -/
import FH.J29_Choice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J29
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

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)

open FH.J27
variable {β ρ μ : ℝ} {L : ℕ}

open FH.J28
variable {g : ℕ → V3_D → ℝ} {Y : V3_D}


lemma tests (r : J11.Concentration R z v) (l : ℕ) (p : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
      ∀ lam, Best S c.str Q (a • z) lam →
        Tests S (a • z) Q lam a v (floorSize Q.s l) ε := by
  have g := eventually_all.mpr fun i => r (unit i) l ε p
  filter_upwards [g] with j h
  filter_upwards [eventually_all.mpr h] with n u
  intro S D Q a lam m i B hb
  exact u i lam m B hb

end FH.J29
#print axioms FH.J29.tests
