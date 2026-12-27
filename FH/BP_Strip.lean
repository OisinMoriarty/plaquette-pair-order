/-
FH.BP_Strip. A uniform one-coordinate interval bound, including null hyperplanes.
-/
import FH.BP_Cover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {u c w : ℝ}
inductive Axis | h | v | t
def coord : Axis → V3 → ℝ
  | .h => fun v => v.1
  | .v => fun v => v.2.1
  | .t => fun v => v.2.2

def span (u : ℝ) := Set.Icc (-(1/8*u)) (1/8*u)
def strip (u c w : ℝ) : Axis → Set V3
  | .h => Set.Icc (c-w) (c+w) ×ˢ (span u ×ˢ span u)
  | .v => span u ×ˢ (Set.Icc (c-w) (c+w) ×ˢ span u)
  | .t => span u ×ˢ (span u ×ˢ Set.Icc (c-w) (c+w))

theorem strip_ms (u c w : ℝ) (i : Axis) : MeasurableSet (strip u c w i) := by
  cases i <;> exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem strip_mem {x : V3} {i : Axis} (hx : x ∈ shifts u) (h : |coord i x-c| ≤ w) :
    x ∈ strip u c w i := by
  obtain ⟨a,b⟩ := abs_le.mp h
  have r : coord i x ∈ Set.Icc (c-w) (c+w) := ⟨by linarith,by linarith⟩
  cases i
  · exact ⟨r,hx.2⟩
  · exact ⟨hx.1,r,hx.2.2⟩
  · exact ⟨hx.1,hx.2.1,r⟩

theorem vol3 (s t p : Set ℝ) : volume (s ×ˢ (t ×ˢ p)) = volume s * (volume t * volume p) := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]

theorem vol_span (u : ℝ) : volume (span u) = er (u/4) := by
  rw [span,Real.volume_Icc];congr 1;ring

theorem vol_shift (u : ℝ) : volume (shifts u) = er (u/4)^3 := by
  change volume (span u ×ˢ (span u ×ˢ span u)) = _
  rw [vol3,vol_span];ring

theorem vol_strip (u c w : ℝ) (i : Axis) :
    volume (strip u c w i) = er (u/4)^2 * er (2*w) := by
  cases i <;> simp only [strip,vol3,vol_span,Real.volume_Icc,show c+w-(c-w)=2*w by ring] <;> ring

theorem outside (hu : 0 < u) (hw : 0 ≤ w) (i : Axis) (c : ℝ) :
    Cover u (8*w/u) (fun v => w < |coord i v-c|) := by
  let A := strip u c w i
  have m : MeasurableSet A := strip_ms _ _ _ _
  refine ⟨by positivity,A.indicator (fun _ => 1),measurable_const.indicator m,?_,?_⟩
  · unfold mean placeE
    rw [lintegral_indicator_const m,one_mul]
    change (volume (shifts u))⁻¹ * (volume.restrict (shifts u)) A ≤ _
    refine (mul_le_mul_left' (Measure.restrict_le_self A) _).trans ?_
    rw [vol_shift,vol_strip,← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by field_simp;exact le_of_eq (by ring))
  · intro v hv
    by_cases a : w < |coord i v-c|
    · simp [bad,a]
    have x : v ∈ A := strip_mem hv (not_lt.mp a)
    simp [bad,a,x]
#print axioms outside
end FH.BP
