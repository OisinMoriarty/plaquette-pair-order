/-
Regular subdivision. Sorting the independent crossing times gives an
ordered simplex. Distinct slots with the same event label do not overlap,
so the full product volume is retained even with repeated event labels.
-/
import FH.Q_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
variable {m : ℕ}
def permSet (Sl : Set (Fin m → ℝ)) (σ : Equiv.Perm (Fin m)) :=
  {s : Fin m → ℝ | StrictMono s ∧ s ∘ σ.symm ∈ Sl}

theorem perm_meas {Sl : Set (Fin m → ℝ)} (h : MeasurableSet Sl) (σ : Equiv.Perm (Fin m)) :
    MeasurableSet (permSet Sl σ) :=
  (sm_meas m).inter (h.preimage (perm_mp σ.symm).measurable)

theorem sorted_vol {Sl : Set (Fin m → ℝ)} (h : MeasurableSet Sl) :
    volume Sl ≤ ∑ σ : Equiv.Perm (Fin m), volume (permSet Sl σ) := by
  classical
  let B := fun σ : Equiv.Perm (Fin m) => (fun t : Fin m → ℝ => t ∘ σ) ⁻¹' permSet Sl σ
  have v : ∀ σ, volume (B σ) = volume (permSet Sl σ) :=
    fun σ => (perm_mp σ).measure_preimage (perm_meas h σ).nullMeasurableSet
  simp_rw [←v]
  refine le_trans (b := volume (⋃ σ ∈ Finset.univ, B σ)) ?_ (measure_biUnion_finset_le _ _)
  refine measure_mono_ae ?_
  filter_upwards [inj_ae m] with t ht
  intro tSl
  obtain ⟨σ,s,_⟩ := sort_unique ht
  refine Set.mem_iUnion.mpr ⟨σ,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,s,?_⟩⟩
  change (t ∘ σ) ∘ σ.symm ∈ Sl
  simpa [Function.comp_assoc] using (show t ∈ Sl from tSl)

theorem ordered {E : Type} {a b : ℝ} {Sl : Set (Fin m → ℝ)} (h : MeasurableSet Sl)
    (e : Fin m → E)
    (hin : ∀ t ∈ Sl, ∀ i, a < t i ∧ t i < b)
    (dis : ∀ t ∈ Sl, ∀ t' ∈ Sl, ∀ i j, e i = e j → t i = t' j → i = j)
    {F : (Fin m → E) → (Fin m → ℝ) → ℝ≥0∞} {K : ℝ≥0∞}
    (hl : ∀ (s : Fin m → ℝ) (σ : Equiv.Perm (Fin m)), StrictMono s → s ∘ σ.symm ∈ Sl → K ≤ F (e ∘ σ) s) :
    K * volume Sl ≤ ∑' y, ∫⁻ s in Sx a b m, F y s := by
  classical
  let L := fun σ : Equiv.Perm (Fin m) => e ∘ σ
  let U := Finset.univ.image L
  have hu : ∀ σ ∈ Finset.univ, L σ ∈ U := fun σ hσ => Finset.mem_image_of_mem L hσ
  refine (mul_le_mul' le_rfl (sorted_vol h)).trans ?_
  rw [←Finset.sum_fiberwise_of_maps_to hu,Finset.mul_sum]
  refine le_trans ?_ (ENNReal.sum_le_tsum U)
  refine Finset.sum_le_sum fun y hy => ?_
  let V := Finset.univ.filter fun σ => L σ = y
  have mem : ∀ σ ∈ V, e ∘ σ = y := fun σ hσ => (Finset.mem_filter.mp hσ).2
  have sep : (↑V : Set _).PairwiseDisjoint (permSet Sl) := by
    refine Set.pairwiseDisjoint_iff.mpr ?_
    rintro σ hσ τ hτ ⟨x,⟨_,p⟩,⟨_,r⟩⟩
    apply Equiv.ext
    intro i
    exact dis _ p _ r _ _ (congrFun ((mem σ hσ).trans (mem τ hτ).symm) i) (by simp)
  have mS : MeasurableSet (⋃ σ ∈ V, permSet Sl σ) :=
    Finset.measurableSet_biUnion V (fun σ _ => perm_meas h σ)
  have sub : (⋃ σ ∈ V, permSet Sl σ) ⊆ Sx a b m := by
    intro x hx
    obtain ⟨σ,_,st,p⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨st,fun i => by simpa using hin _ p (σ i)⟩
  rw [←measure_biUnion_finset sep (fun σ _ => perm_meas h σ), ← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set sub)
  refine setLIntegral_mono' mS fun x hx => ?_
  obtain ⟨σ,k,st,p⟩ := Set.mem_iUnion₂.mp hx
  rw [←mem σ k]
  exact hl x σ st p

end FH.L8
#print axioms FH.L8.ordered
