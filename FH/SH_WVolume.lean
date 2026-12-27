/-
  Exact volume and monotone assembly for charging field energy and padded face layers.
-/
import FH.SH_WRegion
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {A : Set V3} {ρ : ℝ}

def inVol (A : Set V3) (Q : Box) := (volume (region Q ∩ A)).toReal

theorem inVol_nn (A : Set V3) (Q : Box) : 0 ≤ inVol A Q := ENNReal.toReal_nonneg

theorem inVol_eq (h : region Q ⊆ A) : inVol A Q = Q.vol := by
  rw [inVol,Set.inter_eq_self_of_subset_left h,region_vol,ENNReal.toReal_ofReal (volume_nn Q)]

theorem inVol_le (h : volume A ≤ er ρ) (hρ : 0 ≤ ρ) (Q : Box) : inVol A Q ≤ ρ := by
  have hh := (measure_mono (show region Q ∩ A ⊆ A from Set.inter_subset_right)).trans h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rwa [ENNReal.toReal_ofReal hρ] at ht

theorem inVol_ne_top (A : Set V3) (Q : Box) : volume (region Q ∩ A) ≠ ⊤ :=
  ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt
    ((region_vol Q).trans_lt ENNReal.ofReal_lt_top))

theorem inVol_sub (h : MeasurableSet A) : Subcost (inVol A) := by
  intro Q u p
  let W : Ix → Set V3 := fun i => region (p.B i) ∩ A
  have hd : (p.I : Set Ix).PairwiseDisjoint W :=
    fun i hi j hj hne => (p.sep hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hu : (⋃ i ∈ p.I, W i) ⊆ region Q ∩ A := by
    refine Set.iUnion₂_subset fun i hi => ?_
    exact Set.inter_subset_inter_left _ (region_sub (p.dv.sub i hi))
  have he := measure_mono (μ:=volume) hu
  rw [measure_biUnion_finset hd (fun _ _ => (region_meas _).inter h)] at he
  have hm := ENNReal.toReal_mono (inVol_ne_top A Q) he
  rw [ENNReal.toReal_sum (fun i _ => inVol_ne_top A (p.B i))] at hm
  exact hm

theorem Subcost.scale {f : Box → ℝ} (h : Subcost f) (hr : 0 ≤ ρ) : Subcost (fun Q => ρ * f Q) := by
  intro Q u p
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h p) hr

theorem Subcost.sum {ι : Type} (I : Finset ι) (f : ι → Box → ℝ)
    (h : ∀ i ∈ I, Subcost (f i)) : Subcost (fun Q => ∑ i ∈ I, f i Q) := by
  intro Q u p
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i hi => h i hi p

theorem Subcost.add {f g : Box → ℝ} (h : Subcost f) (h' : Subcost g) :
    Subcost (fun Q => f Q + g Q) := by
  intro Q u p
  rw [Finset.sum_add_distrib]
  exact add_le_add (h p) (h' p)

theorem subcost_vol : Subcost Box.vol := by
  intro Q u p
  exact p.dv.vol.le

#print axioms inVol_sub
end FH.QG.SH.MF
