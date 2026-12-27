/-
  Two independent continuous approximations permit a slope cutoff fixed before the accuracy parameter.
-/
import FH.SH_VJoin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {J : V → V} {ε : ℝ}

theorem dense (hJ : L2v Q J) (hε : 0 < ε) :
    ∃ Y : V → V, Continuous Y ∧ en Q (fun x => J x - Y x) ≤ ε ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 4*nE (Y x) ≤ M := by
  have hε' : er (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose g hg hs hh using fun i => N2_dense (indM (hJ.comp i)) (ind_N2 (hJ.comp i)) hε'
  let Y : V → V := fun x i => g i x
  have hy : Continuous Y := continuous_pi hg
  refine ⟨Y,hy,?_,?_⟩
  · let L := hJ.sub (L2v_cont hy)
    unfold en FHE.sq
    rw [integral_finset_sum _ (fun i _ => (L.comp i).isq)]
    calc
      _ ≤ ∑ _i : Fin 3, ε / 3 := Finset.sum_le_sum fun i _ =>
        int_N2 (L.comp i) (by positivity) (le_trans
          (le_of_eq (setLIntegral_congr_fun meas_Q fun x hx => by
            simp only [Y,Pi.sub_apply,Set.indicator_of_mem hx]))
          ((N2_mono (Set.subset_univ _) _).trans (hh i)))
      _ = ε := by simp; ring
  let T := ⋃ i, tsupport (g i)
  have ht : IsCompact T := isCompact_iUnion fun i => (hs i).isCompact
  obtain ⟨R,hR⟩ := ht.bddAbove_image (nE_cont.comp hy).continuousOn
  refine ⟨4 * max R 0,by positivity,fun x => mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
  by_cases hx : x ∈ T
  · exact (hR ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have he : Y x = 0 := funext fun i => by
      change g i x = 0
      exact image_eq_zero_of_notMem_tsupport fun hi => hx (Set.mem_iUnion.2 ⟨i,hi⟩)
    rw [he,nE_zero]
    exact le_max_right _ _

#print axioms dense
end FH.QG.SH.VF
