/-
A countable union of coordinate hyperplanes proves nullness before every
density tilt, even after fixing the discrete labels and the footprint.
-/
import FH.PC_A10
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.PB
open Classical
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}

omit [LinearOrder S] in
theorem noTicks_ref (Y : Sys S) (β : ℝ) : ∀ᵐ ω ∂(Y.ref β), NoTicks ω := by
  unfold Sys.ref
  rw [Measure.ae_sum_iff]
  intro c
  have e : MeasurableEmbedding (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c) :=
    FH.PA.emb_mk c
  rw [e.ae_map_iff]
  refine ae_restrict_of_ae ?_
  change ∀ᵐ u : Fin c.1 → ℝ, ∀ i n, u i ≠ (n : ℕ)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
  rw [ae_iff]
  simpa using Measure.pi_hyperplane (fun _ : Fin c.1 => (volume : Measure ℝ)) i (n : ℝ)

theorem noTicks_piZ (Y : Sys S) (μ κ Cs τ gt : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) :
    ∀ᵐ ω ∂(piZ Y μ κ Cs τ gt M Z), NoTicks ω := by
  unfold piZ nu
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (noTicks_ref Y _)))

open FH.PA
theorem orient_ae (Y : Sys S) (μ κ Cs τ gt : ℝ) (M : ℕ)
    (Z : Finset (S × Fin M)) (ν : Measure Bool) :
    ∀ᵐ θ ∂(piZ Y μ κ Cs τ gt M Z).prod ν, orient θ = θ :=
  (Measure.quasiMeasurePreserving_fst.ae (noTicks_piZ Y μ κ Cs τ gt M Z)).mono
    fun θ h => orient_fixed θ h
end FH.PB
#print axioms FH.PB.orient_meas
#print axioms FH.PB.orient_ae
