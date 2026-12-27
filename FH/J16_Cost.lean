/- Integrate a positive time-dependent envelope before integrating
   the parent list. -/
import FH.J16_Fubini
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


lemma phase_cost [Fintype ι] (s : Sample P₀ c S Q a b lam C)
    (f : ι → ℝ → List Ev → ℝ≥0∞) (joint : ∀ i, Joint (f i))
    (h : ∀ i, hist S b Q lam (fun ℓ => ∫⁻ t in phases, f i t ℓ) ≤
      x * Zfree S b .open_ Q lam) :
    J12.Cost S b Q lam f x := by
  obtain ⟨Φ,hs⟩ := s.rep
  refine ⟨fun i t => hist S b Q lam (f i t) / Zfree S b .open_ Q lam,fun i => ?_,
    fun i t _ => ?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact ((joint i).three hs _ _ _).mul_const _
  · rw [ENNReal.div_mul_cancel s.nz s.fin]
  have each (i : ι) :
      (∫⁻ t in phases, hist S b Q lam (f i t) / Zfree S b .open_ Q lam) ≤ x := by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ ((joint i).three hs _ _ _),← div_eq_mul_inv,
      ENNReal.div_le_iff s.nz s.fin,(joint i).int hs]
    exact h i
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)

lemma length_cost [Fintype ι] (s : Sample P₀ c S Q a b lam C)
    (f : ι → ℝ → List Ev → ℝ≥0∞) (joint : ∀ i, Joint (f i))
    {u : ℝ} (h : ∀ i ℓ, (∫⁻ t in phases, f i t ℓ) ≤ er u * J14.length ℓ) :
    J12.Cost S b Q lam f (er u * er (2 * (J14.rate P₀ c C * Q.s^3))) := by
  refine phase_cost s f joint fun i => (J11.hist_mono (h i)).trans ?_
  rw [J11.hist_mul ENNReal.ofReal_ne_top,mul_assoc]
  exact mul_le_mul_left' s.mean _

end FH.J16
#print axioms FH.J16.length_cost
