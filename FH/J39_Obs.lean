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


lemma mobile (R : Finset Site) (lam : Record) {n : ℕ} (ev : Fin n → FreeEvent)
    {u : ℝ × (Fin n → ℝ) → ℝ} (m : Measurable u) :
    MeasurableSet {y | ¬ Mobile R
      (wordAt lam.wlo (J10.parent lam (lst y.2 ev)) (u y))} := by
  have v := ((DT.Temporal.ordered_tame lam.timed ev).comp
    (measurable_snd : Measurable fun y : ℝ × (Fin n → ℝ) => y.2)).word
    lam.wlo m (fun w => decide (¬ Mobile R w))
  convert (measurableSet_singleton true).preimage v using 1
  ext y; simp [DT.Temporal.order,J10.parent]

lemma joint (o : Site) (E : Patch) (lam : Record) (i : Draw Q.s k cp) :
    J16.Joint (fun t ℓ => J23.frozen E (plot Q k cp o i t) lam ℓ) := by
  intro n ev
  exact ind_meas (mobile (E.sites (plot Q k cp o i 0)) lam ev
    ((measurable_fst.add_const (i.2.2.val:ℝ)).add_const E.t))

end FH.J39
#print axioms FH.J39.joint
