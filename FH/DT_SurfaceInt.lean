/-
Physical spacetime integration over the adaptive division. The disjoint-site argument is the one from HX_WV.occ_split, now with a general integrable integrand.
-/
import FH.DT_Layer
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

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}

def bulk (Q : Box) (F : Site → ℝ → ℝ) :=
  ∫ u in Set.Ioo Q.t0 Q.t1, ∑ x ∈ Q.sites, F x u

theorem bulk_sum (Q : Box) {F : Site → ℝ → ℝ}
    (h : ∀ x, IntegrableOn (F x) (Set.Ioo Q.t0 Q.t1)) :
    bulk Q F = ∑ x ∈ Q.sites, ∫ u in Set.Ioo Q.t0 Q.t1, F x u :=
  integral_finset_sum _ (fun x _ => h x)

theorem bulk_split (D : Dv I B Q S) {F : Site → ℝ → ℝ}
    (h : ∀ x, IntegrableOn (F x) (Set.Ioo Q.t0 Q.t1)) :
    bulk Q F = ∑ i ∈ I, bulk (B i) F := by
  let f := fun i => (Set.Ioo (B i).t0 (B i).t1).indicator (fun t => ∑ x ∈ (B i).sites, F x t)
  have e : ∀ i ∈ I, bulk (B i) F = ∫ t in Set.Ioo Q.t0 Q.t1, f i t := by
    intro i hi
    unfold f
    rw [bulk,setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo (D.sub i hi).2.1 (D.sub i hi).2.2)]
  have m : ∀ i, IntegrableOn (f i) (Set.Ioo Q.t0 Q.t1) :=
    fun i => (integrable_finset_sum (B i).sites (fun x _ => h x)).indicator measurableSet_Ioo
  rw [Finset.sum_congr rfl e,← integral_finset_sum _ fun i _ => m i]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have : ∀ᵐ t : ℝ, t ∉ S := by
    rw [ae_iff]
    simp only [not_not,Set.setOf_mem_eq]
    exact D.cnt.measure_zero _
  refine this.mono fun t ht hQ => ?_
  have hs : Q.sites = (I.filter fun i => t ∈ Set.Ioo (B i).t0 (B i).t1).biUnion
      fun i => (B i).sites := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨i,hi,a,b⟩ := D.cov x hx t hQ.1 hQ.2 ht
      exact ⟨i,⟨hi,b⟩,a⟩
    · rintro ⟨i,⟨hi,_⟩,hx⟩
      exact (D.sub i hi).1 hx
  have dj : ((I.filter fun i => t ∈ Set.Ioo (B i).t0 (B i).t1 : Finset ι) : Set ι).PairwiseDisjoint
      fun i => (B i).sites := fun i hi j hj hne => Finset.disjoint_left.2 fun x hx hx' =>
    hne (D.dis i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 x t hx
      (Finset.mem_filter.1 hi).2 hx' (Finset.mem_filter.1 hj).2)
  rw [hs,Finset.sum_biUnion dj,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by unfold f; rw [Set.indicator_apply]

theorem duration (Q : Box) : volume.real (Set.Ioo Q.t0 Q.t1) = Q.len := by
  rw [Real.volume_real_Ioo,Box.t1,add_sub_cancel_left,max_eq_left Q.hlen.le]

theorem finite_slot (Q : Box) : volume (Set.Ioo Q.t0 Q.t1) ≠ ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

theorem bulk_uniform (Q : Box) (a : ℝ) :
    bulk Q (fun _ _ => a) = a * Q.vol := by
  have s : (Q.sites.card:ℝ) = (Q.L1:ℝ)*Q.L2 := by simp [Box.sites]
  rw [bulk]
  simp only [Finset.sum_const,nsmul_eq_mul,s]
  rw [setIntegral_const,duration,smul_eq_mul,Box.vol]
  ring

theorem center_bulk (P : Params) (m : ℕ) (h : THist) (Q : Box) :
    bulk Q (centerN P m h) = occupancy m h Q - P.ν*Q.vol := by
  have e : ∀ t, ∑ x ∈ Q.sites, centerN P m h x t =
      (count Q.sites (h.word m t):ℝ) - ∑ _x ∈ Q.sites, P.ν := by
    intro t
    simp only [centerN,count,Int.cast_sum,Finset.sum_sub_distrib]
  rw [← bulk_uniform Q P.ν,bulk,bulk,occupancy]
  simp_rw [e]
  exact integral_sub (cnt_int h.1 (h.timed m) Q.sites _ _) (integrableOn_const (finite_slot Q))

theorem bulk_ub (Q : Box) {F : Site → ℝ → ℝ}
    (h : ∀ x, IntegrableOn (F x) (Set.Ioo Q.t0 Q.t1))
    (u : ∀ x t, F x t ≤ 2000) : bulk Q F ≤ 2000*Q.vol := by
  rw [← bulk_uniform Q 2000]
  exact setIntegral_mono_on (integrable_finset_sum Q.sites (fun x _ => h x))
    (integrableOn_const (finite_slot Q)) measurableSet_Ioo
    (fun t _ => Finset.sum_le_sum fun x _ => u x t)

end Oct
end FH.DT
#print axioms FH.DT.Oct.bulk_split
#print axioms FH.DT.Oct.center_bulk
#print axioms FH.DT.Oct.bulk_ub

