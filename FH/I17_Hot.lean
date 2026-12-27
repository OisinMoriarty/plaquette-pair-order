/- Isolate fast propagation seeds. Their total count is controlled by the short-clock tail, independently of the tested phase. -/
import FH.I17_Immobile
import FH.I17_Family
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
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr

def key (n : ℕ) (fl : FreeList) (i : Fin fl.1) :=
  Short17.block n (anchor (fl.2.2 i)) (fl.2.1 i)

def extras (n : ℕ) (fl : FreeList) :=
  Finset.univ.filter fun i => (fl.2.2 i).isPin = false ∧ n/64 < Short17.count n fl (key n fl i)

def penalty_hot (n : ℕ) (fl : FreeList) (z : Cell) :=
  if n/64 < Short17.count n fl z then
    er ((Short17.count n fl z:ℝ) * Real.log (Short17.count n fl z)) else 0

theorem key_meas (n : ℕ) (a : FreeEvent) :
    Measurable fun t => Short17.block n (anchor a) t := by
  unfold Short17.block
  have f : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun z => by
    rw [Int.preimage_floor_singleton]; exact measurableSet_Ico
  exact measurable_const.prodMk (f.comp (measurable_id.mul_const ((n:ℝ)^2)))

theorem extras_meas (n : ℕ) : RealFM fun fl => ((extras n fl).card:ℝ) := by
  intro k ev
  have m (i : Fin k) :
      Measurable fun ts : Fin k → ℝ => Short17.block n (anchor (ev i)) (ts i) :=
    (key_meas n (ev i)).comp (measurable_pi_apply i)
  simp only [extras,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have h : Measurable fun ts : Fin k → ℝ =>
      Short17.count n ⟨k,ts,ev⟩ (key n ⟨k,ts,ev⟩ i) := by
    simp only [Short17.count,Finset.card_filter,key]
    refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun (m j) (m i))
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const h)

theorem extras_le (n : ℕ) (fl : FreeList) (h : 256 ≤ n) :
    er ((extras n fl).card:ℝ) ≤ ∑' z, penalty_hot n fl z := by
  let S := (extras n fl).image (key n fl)
  let F (z : Cell) := Finset.univ.filter fun i : Fin fl.1 =>
    (fl.2.2 i).isPin = false ∧ key n fl i = z
  have hs : extras n fl ⊆ S.biUnion F := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hi,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1,rfl⟩⟩
  have hk := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  refine (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hk)).trans ?_
  rw [Nat.cast_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  refine le_trans ?_ (ENNReal.sum_le_tsum S)
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  have u := (Finset.mem_filter.mp hi).2.2
  rw [penalty_hot,if_pos u]
  have g : Real.exp 1 ≤ Short17.count n fl (key n fl i) :=
    exp_one_le.trans (by exact_mod_cast (show 4 ≤ Short17.count n fl (key n fl i) by omega))
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (Nat.cast_nonneg _)
    ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) g)).mpr g))

#print axioms extras_meas
#print axioms extras_le
end FH.I17
