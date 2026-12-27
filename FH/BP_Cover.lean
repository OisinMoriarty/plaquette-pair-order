/-
FH.BP_Cover. Union and first moment bounds for a shift and averaging the success probability over the side law and any probability mass function on phases.
-/
import FH.BP_Bound
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {u a b : ℝ} {X : V3 → ℝ} {p : V3 → Prop}

theorem cover_all {ι : Type*} (s : Finset ι) {t : ι → V3 → Prop}
    (h : ∀ i ∈ s, Cover u a (t i)) :
    Cover u (s.card*a) (fun v => ∀ i ∈ s, t i v) := by
  have k := sum_bound s (price:=fun _ => a) (cost:=fun i v => bad (t i v)) h
  rw [Finset.sum_const,nsmul_eq_mul] at k
  refine k.mono ?_
  intro v _
  by_cases y : ∀ i ∈ s, t i v
  · simp only [bad,if_pos y]
    exact Finset.sum_nonneg fun i _ => bad_nonneg _
  simp only [bad,if_neg y]
  push_neg at y
  obtain ⟨i,hi,no⟩ := y
  have e := Finset.single_le_sum (f:=fun j => bad (t j v)) (fun _ _ => bad_nonneg _) hi
  simpa only [bad,if_neg no] using e

theorem Cover.list {ι : Type*} (s : List ι) {t : ι → V3 → Prop}
    (ha : 0 ≤ a) (h : ∀ i ∈ s, Cover u a (t i)) :
    Cover u (s.length*a) (fun v => ∀ i ∈ s, t i v) := by
  have k := cover_all s.toFinset (t:=t) (fun i hi => h i (List.mem_toFinset.mp hi))
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (List.toFinset_card_le s)) ha
  simpa using k.raise e

theorem Bound.markov (h : Bound u a X) (hx : ∀ v ∈ shifts u, 0 ≤ X v) (hb : 0 < b) :
    Cover u (a/b) (fun v => X v ≤ b) := by
  rw [div_eq_inv_mul]
  apply (h.smul (inv_nonneg.mpr hb.le)).mono
  intro v hv
  unfold bad
  split
  · exact mul_nonneg (inv_nonneg.mpr hb.le) (hx v hv)
  rename_i k
  rw [inv_mul_eq_div]
  exact (one_le_div hb).mpr (not_le.mp k).le

theorem mean_mono {f g : V3 → ℝ≥0∞} (h : ∀ v ∈ shifts u, f v ≤ g v) : mean u f ≤ mean u g :=
  mul_le_mul_left' (setLIntegral_mono' (meas_cube1 _ _) h) _

theorem Cover.success (h : Cover u a p) (hu : 0 < u) (ha : a ≤ 1/2)
    {g : V3 → ℝ≥0∞} (hg : ∀ v ∈ shifts u, p v → 1 ≤ g v) : 1/2 ≤ mean u g := by
  obtain ⟨_,f,m,k,r⟩ := h.raise ha
  have c : (1:ℝ≥0∞) ≤ mean u (fun v => f v + g v) := by
    rw [← placeE_const (show 0 < 1/8*u by positivity) (1:ℝ≥0∞)]
    apply mean_mono
    intro v hv
    by_cases z : p v
    · exact (hg v hv z).trans le_add_self
    have e := r v hv
    simp only [bad,if_neg z,ENNReal.ofReal_one] at e
    exact e.trans le_self_add
  rw [mean,placeE_add _ _ _ m] at c
  have half : er (1/2) = 1/2 := by simp
  rw [half] at k
  apply ENNReal.le_of_add_le_add_left (a:=1/2) (by simp)
  rw [ENNReal.add_halves]
  exact c.trans (add_le_add k le_rfl)

theorem avg_lower {e : Flag} (hr : 0 < e.r) (law : ∑' ph, e.law ph = 1)
    {F : Box → ℝ≥0∞} (x : ℝ≥0∞)
    (h : ∀ ph u, u ∈ Set.Icc e.r (2*e.r) → x ≤ mean u (fun v => F (cand ph e.x u v))) :
    x ≤ e.avg F := by
  have r : e.r ∈ Set.Icc e.r (2*e.r) := ⟨le_rfl,by linarith⟩
  have e0 : x = ∑' ph, e.law ph * x := by rw [ENNReal.tsum_mul_right,law,one_mul]
  unfold Flag.avg
  refine e0.le.trans (ENNReal.tsum_le_tsum fun ph => mul_le_mul_left' ?_ _)
  split
  · have u := setLIntegral_mono' (μ:=volume) measurableSet_Icc (h ph)
    have a := mul_le_mul_left' u (er e.r)⁻¹
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,show 2*e.r-e.r = e.r by ring,
      mul_comm,mul_assoc,ENNReal.mul_inv_cancel (by simpa using hr) ENNReal.ofReal_ne_top,mul_one] at a
    exact a
  · exact h ph _ r

#print axioms Cover.success
#print axioms avg_lower
end FH.BP
