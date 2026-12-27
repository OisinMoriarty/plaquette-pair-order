import FH.J35_Op
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J35
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)

open FH.J33 (flag Obs)
variable {f₁ f₂ : Obs Q k cp} {x₁ x₂ : ℝ≥0∞}

lemma Op.sum {α : Type} {I : Finset α} {f : α → Obs Q k cp} {x : α → ℝ≥0∞}
    (hs : FH.KQ.Sup S Φ) (h : ∀ i ∈ I, Op S b Q lam k hk cp o (f i) (x i)) :
    Op S b Q lam k hk cp o (fun u t ℓ => ∑ i ∈ I, f i u t ℓ) (∑ i ∈ I, x i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ _ _ => 0,fun _ _ _ _ => measurable_const,?_,fun _ _ _ _ _ _ _ => le_rfl⟩
    apply J12.of_bound
    intro i t ht
    simp [hist,FHG.kernelF]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun y hy => h y (Finset.mem_insert_of_mem hy))) hs

end FH.J35
#print axioms FH.J35.Op.sum
