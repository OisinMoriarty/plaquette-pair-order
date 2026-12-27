/- A prescribed time can fall in a forbidden window at phase measure
   at most twice the window radius. -/
import FH.J16_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J16
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}


def spot (q x t : ℝ) := FH.HX.Sh.ind (t ∈ Set.Icc (x-q) (x+q))

lemma spot_meas {β : Type} [MeasurableSpace β] (q : ℝ)
    {x t : β → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun z => spot q (x z) (t z)) :=
  ind_meas ((measurableSet_le (hx.sub_const q) ht).inter (measurableSet_le ht (hx.add_const q)))

lemma spot_int (q x : ℝ) : (∫⁻ t in phases, spot q x t) ≤ er (2*q) := by
  let V := Set.Icc (x-q) (x+q)
  have m : MeasurableSet V := measurableSet_Icc
  have e : spot q x = V.indicator 1 := by
    ext t;by_cases h : t ∈ V
    · rw [Set.indicator_of_mem h];exact ind_t h
    · rw [Set.indicator_of_notMem h]; exact ind_f h
  rw [e,lintegral_indicator_one m,Measure.restrict_apply m]
  refine (measure_mono Set.inter_subset_left).trans_eq ?_
  rw [show V = _ from rfl,Real.volume_Icc]
  congr 1;ring

def bill (q x t : ℝ) (ℓ : List Ev) :=
  (ℓ.map (fun y => spot q (y.1-x) t)).sum

lemma bill_joint (q x : ℝ) : Joint (bill q x) := by
  intro n ev
  simp only [bill,lst,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  exact Finset.measurable_sum _ fun i _ =>
    spot_meas q (((measurable_pi_apply i).comp measurable_snd).sub_const _) measurable_fst

lemma bill_int (q x : ℝ) (ℓ : List Ev) :
    (∫⁻ t in phases, bill q x t ℓ) ≤ er (2*q) * J14.length ℓ := by
  induction ℓ with
  | nil => simp [bill,J14.length]
  | cons y ℓ ih =>
    simp only [bill,List.map_cons,List.sum_cons,J14.length,List.length_cons,
      Nat.cast_add,Nat.cast_one,ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_one,mul_add,mul_one]
    have m : Measurable (fun t => spot q (y.1-x) t) := spot_meas q measurable_const measurable_id
    rw [lintegral_add_left m,add_comm _ (er _)]
    exact add_le_add (spot_int _ _) ih

end FH.J16
#print axioms FH.J16.bill_int
