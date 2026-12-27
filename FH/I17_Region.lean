/-
  Scalar volume bonuses are exactly additive under every marked grid cut,
  including cuts with prescribed actions at a seam.
-/
import FH.SH_WVolume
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

theorem inside_le (A : Set V3) (Q : Box) : inVol A Q ≤ Q.vol := by
  have h := ENNReal.toReal_mono ((region_vol Q).trans_ne ENNReal.ofReal_ne_top)
    (measure_mono (show region Q ∩ A ⊆ region Q from Set.inter_subset_left))
  rwa [region_vol,ENNReal.toReal_ofReal (volume_nn _)] at h

theorem inside_compl (h : MeasurableSet A) (Q : Box) : inVol A Q + inVol Aᶜ Q = Q.vol := by
  unfold inVol
  rw [← ENNReal.toReal_add (inVol_ne_top _ _) (inVol_ne_top _ _),
    ← Set.diff_eq,measure_inter_add_diff _ h,region_vol,ENNReal.toReal_ofReal (volume_nn Q)]

theorem pieces (d : Dv I B Q S) : (I : Set ι).PairwiseDisjoint fun i => region (B i) := by
  intro i hi j hj hne
  refine Set.disjoint_left.mpr fun z h h' => hne ?_
  obtain ⟨hx,ht,hu⟩ := region_iff.mp h
  obtain ⟨hx',ht',hu'⟩ := region_iff.mp h'
  obtain ⟨t,hl,hr⟩ := exists_between (lt_min hu hu')
  exact d.dis i hi j hj _ t hx ⟨ht.trans_lt hl,(lt_min_iff.mp hr).1⟩
    hx' ⟨ht'.trans_lt hl,(lt_min_iff.mp hr).2⟩

theorem inside_sum (h : MeasurableSet A) (d : Dv I B Q S) :
    ∑ i ∈ I, inVol A (B i) ≤ inVol A Q := by
  let W : ι → Set V3 := fun i => region (B i) ∩ A
  have hd : (I : Set ι).PairwiseDisjoint W :=
    fun i hi j hj hne => (pieces d hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hu : (⋃ i ∈ I, W i) ⊆ region Q ∩ A := by
    refine Set.iUnion₂_subset fun i hi => ?_
    exact Set.inter_subset_inter_left _ (region_sub (d.sub i hi))
  have he := measure_mono (μ:=volume) hu
  rw [measure_biUnion_finset hd (fun _ _ => (region_meas _).inter h)] at he
  have hm := ENNReal.toReal_mono (inVol_ne_top A Q) he
  rw [ENNReal.toReal_sum (fun i _ => inVol_ne_top A (B i))] at hm
  exact hm

theorem inside_division (h : MeasurableSet A) (d : Dv I B Q S) :
    ∑ i ∈ I, inVol A (B i) = inVol A Q := by
  have u := inside_sum h.compl d
  have k := d.vol
  simp only [← inside_compl h,Finset.sum_add_distrib] at k
  exact le_antisymm (inside_sum h d) (by linarith only [u,k])

#print axioms inside_division
end FH.I17
