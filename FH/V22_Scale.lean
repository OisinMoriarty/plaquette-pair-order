/- Passing from rounded spatial volumes to normalized dyadic volumes. -/
import FH.V22_Sum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

theorem box_volume (h : Q.IsCube) (l : Q.s = D) (p : 128 ≤ D) : Q.vol ≤ 4 * D^3 := by
  have v : 0 ≤ D := by linarith
  have a := (abs_le.mp h.2.2.1).2
  rw [l] at a
  norm_num [b₀] at a
  rw [Box.vol,← h.2.1,h.2.2.2,l]
  calc
    _ ≤ 2*D * (2*D) * D := by gcongr <;> linarith
    _ = _ := by ring

theorem cell_volume (p : 128 ≤ d) (l : d ≤ D) :
    cellVol d ≤ d^3 + 384*D^2 := by
  have x : 0 ≤ d := by linarith
  have a := (abs_le.mp (FH.Lof_near x)).2
  calc
    _ ≤ (d+128)^2 * d := by unfold cellVol;gcongr;linarith
    _ ≤ d^3 + 384*d^2 := by nlinarith [mul_le_mul_of_nonneg_right p x]
    _ ≤ _ := by gcongr

theorem scaled_sum (hq : QOk q cq Cq) (v : room (dyadic c j) (last j))
    (l : 1 ≤ c.D) (a : Ix → Vec) (t : 384*qSum q j a ≤ ε*c.D) :
    cellVol (dyadic c j) * qSum q j a ≤ c.D^3 * (qAvg q j a + ε) := by
  have u := fraction_le (zero_le_one.trans l) j
  have y := cell_volume (by linarith [v.big] : 128 ≤ dyadic c j) u
  have x := mul_le_mul_of_nonneg_right y (qSum_nn hq j a)
  have eq : dyadic c j ^ 3 * qSum q j a = c.D^3 * qAvg q j a := by
    rw [dyadic,div_pow,qAvg]
    ring
  linarith only [x,eq,mul_le_mul_of_nonneg_left t (sq_nonneg c.D)]

#print axioms scaled_sum
end FH.V22
