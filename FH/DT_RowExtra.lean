/-
Integrating the last-level excess by the shifted spatial sweep of crowded cells.
-/
import FH.DT_RowSum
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

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

theorem jm_extra : JM (cutX m hm (extra C j)) := by
  intro p w n ev
  unfold cutX extra excess
  exact Measurable.ennreal_ofReal (Finset.measurable_sum _ fun T _ => measurable_const.max
    ((((KP_dm (TT'_meas m) (cut_QM m hm p) (cut_RM m p w ev) T).comp fun n => (n:ℝ)).measb).sub
      (measurable_const.mul ((width_meas (cut_QM m hm p) T).pow_const _))))

theorem sw_est (hd : b₀ ∣ m) (hm : 0 < m) (o : Site) {v : TE → ℝ}
    (v0 : ∀ e, 0 ≤ v e) {X : Test}
    (u : ∀ y, X y h ≤ er (6 * sw m y.1 h.2 v)) :
    place m o X h ≤ er ((b₀:ℝ)/m*6) * er ((h.2.map v).sum) := by

  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : 0 < m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have s0 : 0 ≤ (h.2.map v).sum :=
    List.sum_nonneg fun _ h => by obtain ⟨e,_,rfl⟩ := List.mem_map.1 h; exact v0 e
  have f0 : 0 ≤ (b₀:ℝ)/m*6 := by positivity
  unfold place meanPl
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pl_pos hd hm)).ne' ENNReal.ofReal_ne_top]
  let F := fun i j => 6 * sw m (shifted o i j) h.2 v * m
  have fn : ∀ i j, 0 ≤ F i j :=
    fun i j => mul_nonneg (mul_nonneg (by positivity) (sw_nn v0)) d0.le
  refine le_trans (b := ∑ i ∈ Finset.range (m/b₀), ∑ j ∈ Finset.range (m/b₀), er (F i j)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine le_trans (lintegral_mono (g := fun _ => er (6 * sw m (shifted o i j) h.2 v))
      (fun t => u _)) ?_
    rw [setLIntegral_const,Real.volume_Ico,sub_zero,← ENNReal.ofReal_mul
      (mul_nonneg (by positivity) (sw_nn v0))]
  · simp_rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range (m/b₀)) (fun j _ => fn _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => fn i j),
      ← ENNReal.ofReal_mul f0,← ENNReal.ofReal_mul (mul_nonneg f0 s0)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold F
    simp only [← Finset.sum_mul,← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sw_sum hd hm o h.2 v0)
      (by positivity)) d0.le) (le_of_eq ?_)
    have bn : (b₀:ℝ)*(m/b₀ : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hd
    field_simp
    rw [← bn]
    ring


theorem extra_mix (hd : b₀ ∣ m) (hm : 0 < m) (o : Site) {Φ : ℕ → History → ℝ} {w : V3_D}
    (ms : MeasT Φ m) (thr : Real.exp 1 ≤ threshold P m) (hb : (1024:ℝ) ≤ P.B)
    (bl : (P.B:ℝ) ≤ m) (hj : j ≤ lastLevel P.B m) :
    mix P Φ m w o (cutX m hm (extra (P.C₀*(m:ℝ)^(2*P.σ)) j)) ≤
      er ((b₀:ℝ)/m*6) * ZperF P Φ m w (crowdX P m) := by
  have b0 : 0 < P.B := by exact_mod_cast (show (0:ℝ) < P.B by linarith)
  refine mix_bound hd hm ms jm_extra fun h reg => le_trans ?_
    (mul_le_mul_left' (hot_sum hd hm reg thr) _)
  refine sw_est hd hm o (fun _ => tick_nn _) fun y => ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (hh_level hd hm P y h j)
  refine Finset.sum_le_sum fun T hT => ?_
  have h : T ∈ allTiles P.B (cutBox m hm y) :=
    Finset.mem_biUnion.2 ⟨j,Finset.mem_range.2 (Nat.lt_succ_of_le hj),hT⟩
  exact excess_bound hd reg ((Real.exp_pos _).le.trans thr)
    (hb.trans (width_ge b0 bl h)) (by rw [(mem_tilesAt_D.1 hT).1]; exact (mem_tilesAt_D.1 hT).2.1)
end Rows
end FH.DT
#print axioms FH.DT.Rows.extra_mix
