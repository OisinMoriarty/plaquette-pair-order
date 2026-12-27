import FH.J38_Law
import FH.DT_FreeRadius
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J39
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J14 (Sample)
open FH.J23 (Frame)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}
open FHG (RankRule)
variable {rk : RankRule} {X₀ : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

open FH.QG.SH.Avg (Patch)
open FH.HX.Sh (ind_t ind_f ind_meas)

variable {E : Patch} {Φ : MPot} {ι : Type} [Fintype ι]
variable {M H X σ τ cμ cP Cb Ca : ℝ}

open FH.DT.Free (ratio ratio_pos drift drift_scale drift_one)

def total (X : ℝ) (k cp : ℕ) := 256*ratio k + X*(2*ratio k)*major k cp

lemma pos (h : 0 < X) (k cp : ℕ) : 0 < total X k cp := by
  have rp := ratio_pos k
  unfold total major
  positivity

lemma small (a : ℝ) (hr : 1 ≤ r) (s : 0 ≤ σ)
    (h : r ≤ 256*ratio k) (p : 0 ≤ X) (cp : ℕ) :
    1 ≤ total X k cp * (a^2 + drift σ r) := by
  have z : 0 < r := by linarith
  have v : 0 < drift σ r := by unfold drift; positivity
  have rp := ratio_pos k
  exact (drift_one s hr).trans (mul_le_mul (h.trans
    (le_add_of_nonneg_right (by unfold major; positivity))) (le_add_of_nonneg_left (sq_nonneg _))
    v.le (by unfold total major; positivity))

lemma scale (a : ℝ) (hr : 1 ≤ r) (s : 0 ≤ σ)
    (h : ratio k * (2:ℝ)^j ≤ r) (u : r ≤ (2 * ratio k) * (2:ℝ)^j)
    (p : 0 ≤ X) (rm : Room d k cp) :
    X * ((a^2 + drift σ ((2:ℕ)^j))*d^3) ≤
      Fintype.card (Draw d k cp) * (total X k cp * (a^2+drift σ r)) := by
  have z := rm.1
  have zp : 0 < r := by linarith
  have v : 0 < drift σ r := by unfold drift; positivity
  have rp := ratio_pos k
  have t : d^3 ≤ major k cp * Fintype.card (Draw d k cp) := by
    linarith [rm.size,show 0 < d^3 by positivity]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (drift_scale s hr h u) t
    (by positivity) (by positivity)) p).trans ?_
  unfold total
  linarith [show 0 ≤ (Fintype.card (Draw d k cp):ℝ) * (256*ratio k * (a^2+drift σ r))
    by positivity]

end FH.J39
#print axioms FH.J39.scale
