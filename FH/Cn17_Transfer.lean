/-
FH.Cn17_Transfer. Transfer an ambient shift estimate to any of the placement kernels in F.17. The cost of restricting to the smaller cube is at most the volume ratio.
-/
import FH.Cn17_FirstThree
import FH.BP_Placed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

variable {u κ κ₀ a : ℝ} {p : V3 → Prop} {F : V3 → ℝ≥0∞}
theorem subcube (hu : 0 < u) (hk : κ ≤ 1/8) :
    cubeS κ u ⊆ shifts u := by
  have m := mul_le_mul_of_nonneg_right hk hu.le
  have s := Set.Icc_subset_Icc (neg_le_neg m) m
  exact fun _ h => ⟨s h.1,s h.2.1,s h.2.2⟩

theorem smaller (hu : 0 < u) (k : 0 < κ)
    (hk : κ ≤ 1/8) (h : mean u F ≤ er a) :
    placeE κ u F ≤ er (a/(8*κ)^3) := by
  have h1 : (0:ℝ) < u/4 := by positivity
  have h2 : 0 < 2*(κ*u) := by positivity
  have e : volume (cubeS κ u) = er ((2*(κ*u))^3) := by
    unfold cubeS
    rw [BP.vol3,Real.volume_Icc,show κ*u - -(κ*u) = 2*(κ*u) by ring,ENNReal.ofReal_pow h2.le]
    ring
  have v : volume (shifts u) = er ((u/4)^3) := by
    rw [vol_shift,ENNReal.ofReal_pow h1.le]
  unfold mean placeE at h
  rw [v] at h
  have b : (∫⁻ x in shifts u, F x) ≤ er ((u/4)^3)*er a :=
    (ENNReal.inv_mul_le_iff (by simp [h1]) ENNReal.ofReal_ne_top).mp h
  unfold placeE
  rw [e]
  refine (mul_le_mul_left' ((lintegral_mono' (Measure.restrict_mono (subcube hu hk) le_rfl) (le_refl F)).trans b) _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg er (by field_simp;ring))

theorem transfer (hu : 0 < u) (k₀ : 0 < κ₀) (k : κ₀ ≤ κ) (hk : κ ≤ 1/8)
    (h : Cover u a p)
    (hb : ∀ v, F v ≤ 1) (good : ∀ v ∈ cubeS κ u, p v → F v = 0) :
    placeE κ u F ≤ er (a/(8*κ₀)^3) := by
  obtain ⟨ha,f,_,b,r⟩ := h
  refine le_trans ?_ ((smaller hu (k₀.trans_le k) hk b).trans (ENNReal.ofReal_le_ofReal ?_))
  · apply mul_le_mul_left'
    refine setLIntegral_mono' (meas_cube1 _ _) fun v hv => ?_
    by_cases j : p v
    · rw [good v hv j];exact zero_le _
    refine (hb v).trans ?_
    simpa [bad,j] using r v (subcube hu hk hv)
  · exact div_le_div_of_nonneg_left ha (by positivity) (by gcongr)

#print axioms transfer
end FH.E17
