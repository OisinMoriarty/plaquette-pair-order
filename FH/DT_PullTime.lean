/-
A periodic scalar field contracts with the averaged time slots exactly as a physical-time integral. Each slot is pulled back separately, then the cuts telescope around one period.
-/
import FH.DT_Horizontal
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

def cycle (m : ℕ) (F : ℝ → ℝ) (s : ℝ) := F (if s < m then s else s-m)

theorem progress_key (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L) (v : s ∈ Set.Ico 0 1) :
    slot m L t (progress m L t k s) = k := by
  have e := progress_end a k v
  have d := progress_slot m L t k v
  have u : t ≤ time m L t k.val := by
    simpa only [time_zero] using (time_strict m L t).monotone (Nat.zero_le k.val)
  have r : progress m L t k s ∈ Set.Ico (time m L t 0) (time m L t (0+L)) := by
    rw [time_zero,zero_add,time_L]
    exact ⟨u.trans d.1,e.2⟩
  have h := (slot_iff r (Nat.zero_le _) (show k.val < 0+L by simpa using k.val_lt)).2 d
  simpa only [ZMod.natCast_zmod_val] using h

theorem cycle_eq (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L)
    (v : s ∈ Set.Ico 0 1) (F : ℝ → ℝ) :
    cycle m F (progress m L t k s) = F (liftR m 0 (progress m L t k s)) := by
  have tm : t < m := by simpa only [time_zero] using (in_time a (NeZero.pos L)).2
  have r := progress_end a k v
  rw [cycle,reduce_time (NeZero.pos m) ⟨r.1,by linarith [r.2]⟩]
  split
  next h => rw [if_neg h.not_ge]
  next h => rw [if_pos (le_of_not_gt h)]

theorem pull_one (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L)
    (F : ℝ → ℝ) (C : ZMod L → ℝ) :
    C k * (∫ s in Set.Ico (0:ℝ) 1, F (liftR m 0 (progress m L t k s))) =
    (dt m L)⁻¹ * ∫ u in time m L t k.val..time m L t (k.val+1),
      cycle m (fun r => C (slot m L t r) * F r) u := by
  let R := cycle m (fun r => C (slot m L t r) * F r)
  have w : C k * (∫ s in Set.Ico (0:ℝ) 1, F (liftR m 0 (progress m L t k s))) =
      ∫ s in Set.Ico (0:ℝ) 1, R (time m L t k.val + dt m L * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
    beta_reduce
    rw [mul_comm (dt m L)]
    change C k * _ = cycle m _ (progress m L t k s)
    rw [cycle_eq a k hs,slot_lift,progress_key a k hs]
  rw [w,integral_Ico_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul R (positive m L).ne',mul_zero,add_zero,mul_one,
    time_add,Nat.cast_one,one_mul]
  rfl

theorem sum_val (L : ℕ) [NeZero L] (g : ℕ → ℝ) :
    ∑ k : ZMod L, g k.val = ∑ j ∈ Finset.range L, g j := by
  refine Finset.sum_nbij' ZMod.val (fun i : ℕ => (i:ZMod L))
    (fun k _ => Finset.mem_range.2 k.val_lt) (fun _ _ => Finset.mem_univ _)
    (fun k _ => ZMod.natCast_zmod_val k)
    (fun i hi => ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)) (fun k _ => rfl)

theorem pull_time (a : t ∈ Set.Ico 0 (dt m L)) (F : ℝ → ℝ) (C : ZMod L → ℝ)
    (reg : ∀ a b, IntervalIntegrable (fun r => C (slot m L t r) * F r) volume a b) :
    (∑ k : ZMod L, C k * (∫ s in Set.Ico (0:ℝ) 1, F (liftR m 0 (progress m L t k s)))) =
    ∫ u in Set.Ioo 0 (m:ℝ), (C (slot m L t u) / dt m L) * F u := by
  let R := cycle m (fun r => C (slot m L t r) * F r)
  have tm : t < m := by simpa only [time_zero] using (in_time a (NeZero.pos L)).2
  obtain ⟨hR,e⟩ := open_circle a.1 tm reg
  have ii (k : ℕ) (hk : k < L) : IntervalIntegrable R volume
      (time m L t k) (time m L t (k+1)) := by
    have d := (time_strict m L t).monotone (Nat.zero_le k)
    have f := (time_strict m L t).monotone (Nat.succ_le_of_lt hk)
    rw [time_zero] at d
    rw [time_L] at f
    apply hR.mono_set
    rw [Set.uIcc_of_le ((time_strict m L t).monotone (Nat.le_succ _)),
      Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg _))]
    exact Set.Icc_subset_Icc d f
  simp_rw [pull_one a]
  rw [← Finset.mul_sum,sum_val L (fun k => ∫ u in time m L t k..time m L t (k+1), R u),
    intervalIntegral.sum_integral_adjacent_intervals ii,time_zero,time_L]
  unfold R cycle
  rw [e,intervalIntegral.integral_of_le (Nat.cast_nonneg m),integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun u _ => by ring)

end Oct
end FH.DT
#print axioms FH.DT.Oct.pull_time

