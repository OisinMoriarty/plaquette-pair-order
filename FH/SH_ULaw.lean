/-
  A weighted ordered-simplex law defines a mean on the exact positive support. Lower integrals are superadditive even for arbitrary insertions.
-/
import FH.SH_ISplit
import FH.SH_TPaid
import FH.DR_Upper
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
open FH.QG.SH.Gauge
variable {μ : Mean} {Q : Box} {ρ f g : FreeList → ℝ≥0∞} {Z : ℝ≥0∞} {a A : ℝ} {ι : Type}

def weigh (Q : Box) (ρ f : FreeList → ℝ≥0∞) := bill Q fun fl => ρ fl * f fl

structure Law (Q : Box) (ρ : FreeList → ℝ≥0∞) (Z : ℝ≥0∞) : Prop where
  borel : FM ρ
  mass : weigh Q ρ (fun _ => 1) = Z
  nz : Z ≠ 0
  fin : Z ≠ ⊤

def live (Q : Box) (ρ : FreeList → ℝ≥0∞) (fl : FreeList) :=
  fl.2.1 ∈ simplex Q fl.1 ∧ ρ fl ≠ 0

theorem weigh_mono (h : ∀ fl, live Q ρ fl → f fl ≤ g fl) :
    weigh Q ρ f ≤ weigh Q ρ g := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    setLIntegral_mono' (FH.DR.simplex_meas Q n) fun ts ht => ?_
  by_cases hn : ρ ⟨n,ts,ev⟩ = 0
  · simp only [hn,zero_mul,le_refl]
  · exact mul_le_mul_left' (h _ ⟨ht,hn⟩) _

theorem weigh_add (hr : FM ρ) (hf : FM f) :
    weigh Q ρ (fun fl => f fl + g fl) = weigh Q ρ f + weigh Q ρ g := by
  unfold weigh bill
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun ev => ?_
  simp only [mul_add]
  exact lintegral_add_left ((hr _ _).mul (hf _ _)) _

theorem weigh_super (Q : Box) (ρ f g : FreeList → ℝ≥0∞) :
    weigh Q ρ f + weigh Q ρ g ≤ weigh Q ρ (fun fl => f fl + g fl) := by
  unfold weigh bill
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  simp only [mul_add]
  exact le_lintegral_add _ _

theorem weigh_mul (a : ℝ) (f : FreeList → ℝ≥0∞) :
    weigh Q ρ (fun fl => er a * f fl) = er a * weigh Q ρ f := by
  rw [weigh,weigh,←bill_mul _ _ ENNReal.ofReal_ne_top]
  exact congrArg _ (funext fun _ => mul_left_comm _ _ _)

#print axioms weigh_mono
#print axioms weigh_super
end FH.QG.SH.MF.Tr
