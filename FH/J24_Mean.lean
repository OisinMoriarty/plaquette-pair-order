/- A continuum of admissible translated normal shifts. -/
import FH.J24_Mix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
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
variable {ι : Type} [Fintype ι] {Φ : MPot} {X : ℝ≥0∞}
  {g : ℝ → ι → ℝ → List Ev → ℝ≥0∞}


lemma mean (s : Sample P₀ c S Q a b lam C) (m : Pair g)
    (h : ∀ y ∈ phases, J12.Cost S b Q lam (g y) X) :
    J12.Cost S b Q lam (fun i t ℓ => ∫⁻ y in phases, g y i t ℓ) X := by
  obtain ⟨Φ,hs⟩ := s.rep
  let f := fun i (y t : ℝ) => hist S b Q lam (g y i t)
  let p := fun i t => ∫⁻ y in phases, f i y t
  have hm (i : ι) : Measurable (Function.uncurry (f i)) := m.total hs b Q lam i
  have pm (i : ι) : Measurable (p i) := (hm i).lintegral_prod_left
  refine ⟨fun i t => p i t / Zfree S b .open_ Q lam,
    fun i => (pm i).div_const _,fun i t _ => ?_,?_⟩
  · rw [ENNReal.div_mul_cancel s.nz s.fin,← (m.joint i t).int hs]
  simp only [div_eq_mul_inv]
  simp_rw [lintegral_mul_const _ (pm _),← Finset.sum_mul]
  rw [← div_eq_mul_inv,ENNReal.div_le_iff s.nz s.fin]
  have e (i : ι) : (∫⁻ t in phases, p i t) =
      ∫⁻ y in phases, ∫⁻ t in phases, f i y t :=
    (lintegral_lintegral_swap (hm i).aemeasurable).symm
  simp_rw [e]
  rw [← lintegral_finset_sum _ (fun i _ => (hm i).lintegral_prod_right)]
  exact (setLIntegral_mono' mp (fun y hy => obs (h y hy))).trans (by simp [v1])

end FH.J24
#print axioms FH.J24.mean
