/-
Split observations on either side of a temporal cut. For the converse estimate a positive pair has exactly the recovered intermediate word, so its sum pays no entropy of a word.
-/
import FH.DT_TimeProduct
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

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}
variable {R : Finset Site} {x y z : XR Q.sites}
variable {A B C : Finset ℝ}

theorem Exact.flags (p : Exact Q.sites π L s x z y)
    (hA : ∀ t ∈ A, t ≤ s) (hB : ∀ t ∈ B, s ≤ t)
    (h : Flags Q.sites (A ∪ B) (exw Q.sites x) (order π L)) :
    Flags Q.sites A (exw Q.sites x) (lo π L s) ∧
    Flags Q.sites B (exw Q.sites z) (hi π L s) := by
  rw [show order π L = lo π L s ++ hi π L s from order_cut p.pres p.avoid] at h
  constructor
  · intro t ht
    rw [← p.path.wordL (hA t ht)]
    exact h t (Finset.mem_union_left _ ht)
  · intro t ht
    rw [← p.path.wordR (hB t ht)]
    exact h t (Finset.mem_union_right _ ht)

theorem separate (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (hp : InRegion Q.sites π)
    (pu : ∀ q ∈ π, q.t ≠ s) (pl : ∀ q ∈ L, q.1 ≠ s)
    (h : Srt L) (p : ∀ e ∈ L, Q.t0 < e.1 ∧ e.1 < Q.t1)
    (hA : ∀ t ∈ A, t ≤ s) (hB : ∀ t ∈ B, s ≤ t) :
    sample P Φ Q π (A ∪ B) x y L ≤ er (Real.exp (cost hs P.ε₀)) * via P Φ Q π A B hs x y L := by
  rw [sample_list h,via_list hs h p]
  unfold kept
  by_cases fl : Flags Q.sites (A ∪ B) (exw Q.sites x) (order π L)
  · rw [if_pos fl]
    by_cases z : density P Φ Q π L x y = 0
    · rw [z]; exact zero_le _
    have ex := exact_at hp pu pl z
    obtain ⟨fl1,fl2⟩ := ex.flags hA hB fl
    refine le_trans ?_ (mul_le_mul_left' (Finset.single_le_sum (fun _ _ => zero_le _)
      (Finset.mem_univ (seam Q.sites π L s x))) _)
    unfold lo at fl1
    unfold hi at fl2
    rw [if_pos (show Flags (first Q hs).sites A (exw (first Q hs).sites x) _ from fl1),
      if_pos (show Flags (last Q hs).sites B (exw (last Q hs).sites (seam Q.sites π L s x)) _ from fl2)]
    exact (together hs hΦ ex).1
  · rw [if_neg fl]; exact zero_le _

theorem reunite (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (hp : InRegion Q.sites π)
    (pu : ∀ q ∈ π, q.t ≠ s) (pl : ∀ q ∈ L, q.1 ≠ s)
    (h : Srt L) (p : ∀ e ∈ L, Q.t0 < e.1 ∧ e.1 < Q.t1) :
    via P Φ Q π ∅ ∅ hs x y L ≤ er (Real.exp (cost hs P.ε₀)) * sample P Φ Q π ∅ x y L := by
  rw [sample_list h,via_list hs h p]
  simp only [kept,Flags,Finset.notMem_empty,false_implies,implies_true,if_true]
  change ∑ z : XR Q.sites, pair P Φ Q π L hs x z y ≤ _
  rw [Finset.sum_eq_single (seam Q.sites π L s x)]
  · by_cases z : pair P Φ Q π L hs x (seam Q.sites π L s x) y = 0
    · rw [z]; exact zero_le _
    exact (together hs hΦ (exact_pair hp pu pl z)).2
  · intro z _ k
    by_contra w
    exact k (exact_pair hp pu pl w).id.symm
  · simp

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.separate
#print axioms FH.DT.Temporal.reunite

