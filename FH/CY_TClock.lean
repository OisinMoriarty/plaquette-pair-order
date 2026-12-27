/-
Time lift as an integrated indicator on the directed interval, with explicit wrap at the period.
-/
import FH.CY_TTel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

def tick (Q : Box) (J : ℕ) (a t : ℝ) : ℝ := if inT Q J t then
  (if a ≤ t then 1 else 0) - (if a ≤ md J Q.t0 then 1 else 0) +
  (if t < md J Q.t0 then 1 else 0) else 0

def spanT (Q : Box) (J : ℕ) (a : ℝ) := ∫ s in (0:ℝ)..J, tick Q J a s

def gateT (Q : Box) (J : ℕ) (t : ℝ) : ℝ := if inT Q J t then 1 else 0

theorem tick_int (Q : Box) (J : ℕ) [NeZero J] (a : ℝ) :
    IntervalIntegrable (tick Q J a) volume 0 J := by
  have m : Measurable (tick Q J a) := by
    unfold tick
    exact Measurable.ite (inT_meas Q)
      (((Measurable.ite measurableSet_Ici measurable_const measurable_const).sub
        measurable_const).add
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)) measurable_const
  refine (intervalIntegrable_const (c:=(3:ℝ))).mono_fun' m.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  simp only [tick,Real.norm_eq_abs]
  split_ifs <;> norm_num

theorem gate_int (Q : Box) (J : ℕ) [NeZero J] :
    IntervalIntegrable (gateT Q J) volume 0 J := by
  have m : Measurable (gateT Q J) :=
    Measurable.ite (inT_meas Q) measurable_const measurable_const
  refine (intervalIntegrable_const (c:=(1:ℝ))).mono_fun' m.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  simp only [gateT,Real.norm_eq_abs]
  split_ifs <;> norm_num

theorem ae_before (J : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (J:ℝ) := by
  simp [ae_iff]

theorem tick_integral (Q : Box) (J : ℕ) [NeZero J] {n : ℕ} (u v : Fin n → ℝ) :
    (∫ t in (0:ℝ)..J, ∑ i, tick Q J (u i) t * v i) =
      ∑ i, spanT Q J (u i) * v i := by
  rw [intervalIntegral.integral_finset_sum (fun i _ => (tick_int Q J (u i)).mul_const (v i))]
  exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_mul_const _ _

#print axioms tick_integral
end FH.CY
