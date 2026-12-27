/- Finite additivity is used only for measurable charges. -/
import FH.J21_Multiplicity
import FH.J22_AE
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


variable {ι α β : Type} [Fintype ι] {I : Finset α}
    {f : α → ι → ℝ → List Ev → ℝ≥0∞} {x : α → ℝ≥0∞}

lemma add_cost (hs : FH.KQ.Sup S Φ)
    (h : ∀ j ∈ I, J12.Cost S b Q lam (f j) (x j))
    (m : ∀ j ∈ I, ∀ i, ∀ t ∈ phases, Meas (f j i t)) :
    J12.Cost S b Q lam (fun i t ℓ => ∑ j ∈ I, f j i t ℓ) (∑ j ∈ I, x j) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply of_bound
    intro i t ht
    simp [hist,FHG.kernelF]
  | @insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
        (fun y hy => m y (Finset.mem_insert_of_mem hy))) hs (m j (Finset.mem_insert_self ..))

lemma image_le [DecidableEq β] (I : Finset α) (p : α → β)
    (g : β → ℝ) (n : ∀ b, 0 ≤ g b) :
    ∑ i ∈ I.image p, g i ≤ ∑ i ∈ I, g (p i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [Finset.image_insert,Finset.sum_insert hj]
    by_cases z : p j ∈ I.image p
    · rw [Finset.insert_eq_of_mem z]
      exact ih.trans (le_add_of_nonneg_left (n _))
    · rw [Finset.sum_insert z]
      exact add_le_add le_rfl ih

end FH.J23
#print axioms FH.J23.add_cost
