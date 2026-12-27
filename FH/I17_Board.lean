/- Classify each block of a marked pressure division against the selected rectangular slabs. -/
import FH.I17_Damp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {p M V : ℝ} {y : Ev} {ℓ : List Ev}

variable {t : Boxes ι} {n : ℕ} {σ : ℝ}

def cover (t : Boxes ι) := ⋃ i ∈ t.I, region (t.R i)

theorem cover_meas (t : Boxes ι) : MeasurableSet (cover t) :=
  MeasurableSet.biUnion t.I.countable_toSet (fun _ _ => region_meas _)

theorem cover_iff {z : V3} :
    z ∈ cover t ↔ ∃ i ∈ t.I, z ∈ region (t.R i) := by
  simp [cover]

theorem cover_vol (t : Boxes ι) (h : ∀ i ∈ t.I, region (t.R i) ⊆ region Q) :
    inVol (cover t) Q = ∑ i ∈ t.I, (t.R i).vol := by
  have hs : cover t ⊆ region Q := Set.iUnion₂_subset h
  rw [inVol,Set.inter_eq_self_of_subset_right hs,cover,
    measure_biUnion_finset t.sep (fun _ _ => region_meas _)]
  simp only [region_vol]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (volume_nn _)

theorem fits (P : Params) (G : Graph) (hz : ∀ i ∈ t.I, t.z i = 0) :
    t.Fits P (fixed P G t.b) := by
  have fl : ∀ Q, Flat P (fixed P G t.b) Q t.b :=
    fun _ => ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨fun Q _ => fl Q,?_⟩
  intro i hi Q _
  rw [hz i hi,add_zero]
  exact fl Q

theorem classify (t : Boxes ι) (σ : ℝ) (hQ : Block Q (mesh n)) :
    Disjoint (region Q) (cover t) ∨ region Q ⊆ cover t ∨
      scale σ n * Q.vol ≤ t.layer σ n Q := by
  by_cases he : ∃ i ∈ t.I, (region Q ∩ region (t.R i)).Nonempty
  swap
  · refine Or.inl (Set.disjoint_left.mpr fun z hz hz' => ?_)
    obtain ⟨i,hi,hz'⟩ := cover_iff.mp hz'
    exact he ⟨i,hi,z,hz,hz'⟩
  obtain ⟨i,hi,hh⟩ := he
  by_cases ho : region Q ⊆ region (t.R i)
  · exact Or.inr (Or.inl fun z hz => cover_iff.mpr ⟨i,hi,ho hz⟩)
  have hs := inVol_eq (skin_cover hQ hh ho)
  refine Or.inr (Or.inr (mul_le_mul_of_nonneg_left ?_ (scale_nn _ _)))
  exact hs.symm.trans_le (Finset.single_le_sum (f:=fun j => inVol (skin (t.R j) n) Q)
    (fun _ _ => inVol_nn _ _) hi)

#print axioms cover_vol
#print axioms classify
end FH.I17
