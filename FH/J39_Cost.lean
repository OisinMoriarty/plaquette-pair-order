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


lemma avg {f : ι → ℝ → List Ev → ℝ≥0∞} {x : ℝ≥0∞}
    (s : Sample P₀ c S Q a b lam C)
    (m : ∀ i, J16.Joint (f i))
    (h : ∀ t ∈ phases, hist S b Q lam (fun ℓ => ∑ i, f i t ℓ) ≤
      Fintype.card ι * x * Zfree S b .open_ Q lam) :
    J12.Cost S b Q lam f x := by
  obtain ⟨Φ,hs⟩ := s.rep
  refine ⟨fun i t => hist S b Q lam (f i t) / Zfree S b .open_ Q lam,fun i => ?_,
    fun i t _ => ?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact ((m i).three hs _ _ _).mul_const _
  · rw [ENNReal.div_mul_cancel s.nz s.fin]
  simp only [div_eq_mul_inv]
  rw [← lintegral_finset_sum _ (fun i _ => ((m i).three hs _ _ _).mul_const _)]
  refine le_trans (b:=∫⁻ _t in phases, Fintype.card ι * x) ?_ (by simp [J10.v1])
  refine lintegral_mono_ae ((ae_restrict_iff' J10.mp).mpr (Eventually.of_forall fun t ht => ?_))
  rw [← Finset.sum_mul,← div_eq_mul_inv,ENNReal.div_le_iff s.nz s.fin]
  exact (J14.le_hist_sum _ (fun i => f i t)).trans (h t ht)

end FH.J39
#print axioms FH.J39.avg
