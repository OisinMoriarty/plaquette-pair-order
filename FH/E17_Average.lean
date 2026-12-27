/-
FH.E17_Average. Exclusion is small for any law on phases, for fixed, mixed and random sides.
-/
import FH.E17_Faces
import FH.BP_Cover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

theorem placed {u κ : ℝ} (hu : 0 < u) (a : 8192 ≤ 8*κ*u) (ph : Phase) (z : V3) :
    placeE κ u (fun v => if Excl (cand ph z u v) then 1 else 0) ≤ er (1/25) := by
  have e : cubeS κ u = shifts (8*κ*u) := by
    unfold shifts cubeS
    rw [show (1:ℝ)/8*(8*κ*u) = κ*u by ring]
  obtain ⟨_,f,_,h,g⟩ := pair a hu ph z
  unfold placeE
  rw [e]
  refine le_trans (mean_mono ?_) h
  intro v hv
  refine le_trans ?_ (g v hv)
  split
  · rename_i he
    have n : ¬ B.Excl (cand ph z u v) := by
      rintro q
      obtain ⟨j,e|e⟩ := he
      · exact (q j).1.not_ge e
      · exact (q j).2.not_ge e
    simp [bad,n]
  · exact zero_le _

theorem avg {r : Cnd} (hu : 0 < r.r) (hk : 0 < r.κ) (law : ∑' ph, r.law ph = 1)
    (a : 8192 ≤ 8*r.κ*r.r) :
    r.avg (fun Q' => if Excl Q' then 1 else 0) < 1/20 := by
  have h : r.avg (fun Q' => if Excl Q' then 1 else 0) ≤ er (1/25) := by
    refine le_trans ?_ (avg_const r hu hk law (er (1/25))).le
    unfold Cnd.avg
    refine ENNReal.tsum_le_tsum fun ph => mul_le_mul_left' ?_ _
    split
    · refine mul_le_mul_left' (setLIntegral_mono' measurableSet_Icc fun u h => ?_) _
      rw [placeE_const (mul_pos hk (hu.trans_le h.1))]
      exact placed (hu.trans_le h.1) (a.trans (mul_le_mul_of_nonneg_left h.1 (by positivity))) _ _
    · rw [placeE_const (mul_pos hk hu)]
      exact placed hu a _ _
  refine lt_of_le_of_lt h ?_
  rw [← show er (1/20) = 1/20 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

#print axioms avg
end FH.E17
