/- A bound for any one patch whose aspect ratio is in the range
   covered by the translated trace estimate. -/
import FH.J25_Amount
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


def In (Q : Box) (k cp : ℕ) (o : Site) (E : Patch) : Prop :=
  ∀ i : Draw Q.s k cp, ∀ t ∈ phases, E.Inside (plot Q k cp o i t) Q.s (floorSize Q.s k/4)

def price (P : Params) (E : Patch) (lam : Record) (V : Box) (ℓ : List Ev) :=
  er |face P V lam ℓ E|

def Paid (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (k cp : ℕ) (o : Site) (E : Patch) (X : ℝ) : Prop :=
  J12.Cost S b Q lam (fun i t => price S.P E lam (plot Q k cp o i t)) (er X)

lemma price_meas (P : Params) (E : Patch) (V : Box) (lam : Record) :
    Meas (price P E lam V) := face_meas P E V lam (fun x => er |x|)

lemma short (s : J23.Frame P₀ c S Q a b lam C k cp U)
    (hr : 1 ≤ r) (hrd : r ≤ Q.s) (hrn : r ≤ N)
    (inE : In Q k cp o E) (sz : E.Sized r) :
    Paid S b Q lam k cp o E (r/2 * fee U a Q.s S.P.σ N) := by
  obtain ⟨Φ,hs⟩ := s.rep
  have c₁ : J12.Cost S b Q lam (fun _ : Draw Q.s k cp => fun _ _ => er (r^2*a)) (er (r^2*a)) :=
    of_bound fun _ _ _ => le_of_eq (J11.hist_const _)
  have c₂ := (s.free r o E hr hrd sz inE).mul (er (r^2/a)) ENNReal.ofReal_ne_top
  have a₀ := s.ap
  have u := s.up
  have p : 0 < r := zero_lt_one.trans_le hr
  refine (c₁.add c₂ hs (fun _ _ _ _ _ => measurable_const)).mono ?_ ?_
  · intro i t _
    refine J11.hist_mono fun ℓ => ?_
    dsimp only [price,face]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (by unfold hfun; positivity))]
    exact ENNReal.ofReal_le_ofReal (young s.ap s.au hr _)
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    exact ENNReal.ofReal_le_ofReal (amount s.up s.ap hr hrd hrn s.ok.exp.σpos.le)

end FH.J25
#print axioms FH.J25.short
