/-
The checkerboard pressure estimate for a fixed torus, with a positive area discount uniform in its sample phase and test width.
-/
import FH.DT_AnchorSchedule
import FH.DT_Columns
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Anchor
open Classical Net Oct Exam Inspect Squares
variable {m L i j k n a b : ℕ} [NeZero m] [NeZero L] {p : Pad} {t s : ℝ}
variable {x y : ZMod m} {u v : Spot} {h : THist} {c : Hues i} {P : Params}
variable {g : flatRoots m L i c → Bool} {z z' : Grid m L} {τ : ℝ}
variable {str D C q e cμ cp : ℝ} {z₀ : State} {Φp : State → ℕ → FHG.MPot}
open FH.F4


def payment (τ C e D σ : ℝ) :=
  208 + |overhead τ C e D| * (512*225*Net.geom σ)

theorem scale_credit (r : 3 ≤ i) (d : 2^i ≤ m) (ht : t ∈ Set.Ico 0 (dt m L))
    (g : flatRoots m L i c → Bool) (z : 0 ≤ net τ) :
    (net τ / 64)*((2:ℝ)^i)^2 * tally g ≤ net τ*credit (mesh m i) Pad.box (requests t g) := by
  have a : 8*(size i:ℝ) = (2:ℝ)^i := by exact_mod_cast eight r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area_credit r d ht g) z)
  rw [← a]
  exact le_of_eq (by ring)

theorem charge_total (r : 8 ≤ i) (u : i ≤ Nat.log 2 m) (hσ : 0 < P.σ) :
    104*(m:ℝ)^2 + overhead τ C e D * Partition.weightCost Pad.box (mesh m i) P.σ ≤
      payment τ C e D P.σ * Net.fee P m i := by
  have k : 0 ≤ Partition.weightCost Pad.box (mesh m i) P.σ :=
    Finset.sum_nonneg fun p _ => Real.rpow_nonneg (by rw [Pad.width]; positivity) _
  have a := mul_le_mul_of_nonneg_left (mesh_bound hσ r u) (abs_nonneg (overhead τ C e D))
  have b := mul_le_mul_of_nonneg_right (le_abs_self (overhead τ C e D)) k
  unfold payment
  linarith only [a,b,fee_seam hσ u]

theorem column (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (s : Partition.Supply z₀ m (Φp z₀ m) str D q e) (ok : POk z₀.P τ cμ cp)
    (ch : Mirror.Chron z₀.Φ) (b : Transfer.Bare z₀.P z₀.Φ C) (hC : 0 ≤ C)
    (h : 0 ≤ str) (he : 0 ≤ e) (hσ : 0 < z₀.P.σ)
    (hε : z₀.P.ε₀ ≤ tiny τ cμ cp C) (ht : t ∈ Set.Ico 0 (dt m (binsT m)))
    (r : 8 ≤ i) (u : i < Nat.log 2 m) :
    ColumnPressure z₀.P (tor Φp z₀) m i (payment τ C e D z₀.P.σ) (net τ/64) t := by
  intro c g
  have d := Net.size_le u.le
  have v : binsT m ≤ m := Net.size_le le_rfl
  have j := scheduled hm (by omega : 3 ≤ i) d v τ t g
  have a := supplied hd hm (division hm i τ t) j (seen_filter t g) s ok ch b hC h he hσ hε
  refine a.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have ng : 0 ≤ net τ := (net_pos (ok.tau ▸ gross_pos z₀.P)).le
  have w := scale_credit (by omega : 3 ≤ i) d ht g ng
  linarith only [w,charge_total (τ:=τ) (C:=C) (e:=e) (D:=D) r u.le hσ]

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.column

