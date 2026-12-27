/-
  Add the integrated vertical current over arbitrary box divisions, preserving the field and the exact words.
-/
import FH.SH_YVertical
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
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}
variable {I : Finset ι} {B : ι → Box} {S : Set ℝ}

open Classical in
theorem UnitField.vertical_split (vf : UnitField β) (P : Params) (D : Dv I B Q S) (w : Word) (l : List Timed) {u : ι → Word} {l' : ι → List Timed}
    (h : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (l' i) t x = wordAt w l t x) : vertical P β Q w l = ∑ i ∈ I, vertical P β (B i) (u i) (l' i) := by
  have e1 : ∀ i ∈ I, vertical P β (B i) (u i) (l' i) = ∫ t in Set.Ioo Q.t0 Q.t1, (Set.Ioo (B i).t0 (B i).t1).indicator (totalWire P β (B i).sites w l) t := fun i hi => by
    rw [vertical_set, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo (D.sub i hi).2.1 (D.sub i hi).2.2)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    beta_reduce
    unfold totalWire wire
    exact Finset.sum_congr rfl fun x hx => by rw [h i hi x hx t ht.1 ht.2]
  rw [Finset.sum_congr rfl e1, vertical_set, ← integral_finset_sum _ fun i _ => ?_]
  · refine setIntegral_congr_ae measurableSet_Ioo ?_
    have : ∀ᵐ t : ℝ, t ∉ S := by rw [ae_iff]; simp only [not_not, Set.setOf_mem_eq]; exact D.cnt.measure_zero _
    refine this.mono fun t ht hQ => ?_
    have hs : Q.sites = (I.filter fun i => t ∈ Set.Ioo (B i).t0 (B i).t1).biUnion fun i => (B i).sites := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx; obtain ⟨i, hi, a, b⟩ := D.cov x hx t hQ.1 hQ.2 ht; exact ⟨i, ⟨hi, b⟩, a⟩
      · rintro ⟨i, ⟨hi, _⟩, hx⟩; exact (D.sub i hi).1 hx
    unfold totalWire
    have dj : ((I.filter fun i => t ∈ Set.Ioo (B i).t0 (B i).t1 : Finset ι) : Set ι).PairwiseDisjoint fun i => (B i).sites := fun i hi j hj hne => Finset.disjoint_left.2 fun x hx hx' =>
      hne (D.dis i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 x t hx (Finset.mem_filter.1 hi).2 hx' (Finset.mem_filter.1 hj).2)
    rw [hs, Finset.sum_biUnion dj, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by rw [Set.indicator_apply]
  · exact (vf.total_int P w l (B i).sites Q.t0 Q.t1).indicator measurableSet_Ioo

#print axioms UnitField.vertical_split
end FH.QG.SH.MF
