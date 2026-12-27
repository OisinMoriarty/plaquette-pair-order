/- Summing over a sigma type does not require distinct representatives. -/
import FH.J23_Index
import FH.J23_Sum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


lemma sum_le (P : Params) (V : Box) (k : ℕ) (f : Box × Tile → ℝ) (h : ∀ p, 0 ≤ f p) :
    (∑ p ∈ coreTiles P V k, f p) ≤
      ∑ j ∈ Finset.range (levels P V.s k), ∑ q ∈ slots k j, f (addr V k q) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (cover P V k) (fun i _ _ => h i)).trans ?_
  exact (image_le _ _ f h).trans_eq (Finset.sum_sigma _ _ _)


lemma sum_er (P : Params) (V : Box) (k : ℕ) (f : Box × Tile → ℝ) :
    er (∑ p ∈ coreTiles P V k, f p) ≤
      ∑ j ∈ Finset.range (levels P V.s k), ∑ q ∈ slots k j, er (f (addr V k q)) := by
  let g := fun p => max (f p) 0
  have h : ∀ p, 0 ≤ g p := fun p => le_max_right _ _
  refine le_trans (ENNReal.ofReal_le_ofReal
    (le_trans (Finset.sum_le_sum (fun p _ => (le_max_left (f p) 0))) (sum_le P V k g h))) ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun q _ => h _))]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => h _)]
  exact Finset.sum_le_sum fun _ _ => by simp [g]

end FH.J23
#print axioms FH.J23.sum_er
