/-
FH.Cn17_Mixture. Extending uniform per-side bounds to arbitrary phase laws and fixed or uniformly random side lengths.
-/
import FH.Cn17_Placement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

variable {r : Cnd} {x : ℝ≥0∞} {f : Box → ℝ≥0∞}

theorem side_min (r : Cnd) {u : ℝ} (m : u ∈ r.sides) : r.r ≤ u := by
  unfold Cnd.sides at m
  split at m
  · exact m.1
  · exact (Set.mem_singleton_iff.mp m).ge

theorem avg_upper (hr : 0 < r.r) (hk : 0 < r.κ) (law : ∑' ph, r.law ph = 1)
    (h : ∀ ph, r.law ph ≠ 0 → ∀ u ∈ r.sides,
      placeE r.κ u (fun v => f (cand ph r.x u v)) ≤ x) :
    r.avg f ≤ x := by
  refine le_trans ?_ (avg_const r hr hk law x).le
  unfold Cnd.avg
  refine ENNReal.tsum_le_tsum fun ph => ?_
  by_cases p : r.law ph = 0
  · simp [p]
  refine mul_le_mul_left' ?_ _
  split
  · rename_i k
    refine mul_le_mul_left' (setLIntegral_mono' measurableSet_Icc fun u hu => ?_) _
    rw [placeE_const (mul_pos hk (hr.trans_le hu.1))]
    exact h ph p u (by simpa only [Cnd.sides,if_pos k] using hu)
  · rename_i k
    rw [placeE_const (mul_pos hk hr)]
    exact h ph p _ (by simp [Cnd.sides,k])

theorem prob_upper (hr : 0 < r.r) (hk : 0 < r.κ) (law : ∑' ph, r.law ph = 1)
    (h : ∀ Q, f Q ≤ 1) : r.avg f ≤ 1 :=
  (avg_mono r (g:=fun _ => 1) h).trans (avg_const r hr hk law 1).le

#print axioms avg_upper
end FH.E17
