/- Opposite side faces of a narrow slab. -/
import FH.J26_Axis
import FH.J24_Avg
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


lemma narrow_side (s : J23.Frame P₀ c S Q a b lam C k cp U)
    (hr : 1 ≤ r) (hrd : r ≤ Q.s) (hrn : r ≤ N) (inE : In Q k cp o E)
    (h : Narrow E i₀ r Q.s) (u : i₀ ≠ i₁) :
    Paid S b Q lam k cp o (side E i₁ p) (2 * Q.s * fee U a Q.s S.P.σ N) := by
  obtain ⟨l,x,y⟩ := narrow_band (p:=p) h (zero_le_one.trans hr) u
  refine (J25.strip s hr hrd hrn (side_in h.dt.le inE) x).mono ?_
  exact mul_le_mul_of_nonneg_right y (fee_nonneg s.up s.ap
    (zero_lt_one.trans_le s.size) ((zero_lt_one.trans_le hr).trans_le hrn))

lemma opposed (hs : FH.KQ.Sup S Φ) (xp : 0 ≤ X)
    (x : Paid S b Q lam k cp o E X) (y : Paid S b Q lam k cp o G X) :
    Diff S b Q lam k cp o E G (2*X) := by
  refine (J12.Cost.add x y hs (fun _ _ _ => price_meas _ _ _ _)).mono ?_ ?_
  · intro i t _
    refine J11.hist_mono fun ℓ => ?_
    dsimp only [J25.price,gap]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
  · rw [two_mul, ENNReal.ofReal_add xp xp]

end FH.J26
#print axioms FH.J26.narrow_side
#print axioms FH.J26.opposed
