/-
FH.BP_GapCharge. B.13 short-gap test. A free-free gap is charged to the later event and a mixed gap to the free event. Two caps contribute zero.
-/
import FH.BP_Pairs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {fl : FreeList} {G : Graph} {lam : Record} {rk : RankRule} {q x y : ℝ}

def loss (Q : Box) (fl : FreeList) (i : Fin fl.1) :=
  peak (gap Q.s) (prev Q.t0 fl.2.1 i) (fl.2.1 i) (slots Q)

def atTime (Q : Box) (fl : FreeList) (t : ℝ) :=
  ∑ i, if fl.2.1 i = t then loss Q fl i else 0

theorem loss_nn (Q : Box) (fl : FreeList) (i : Fin fl.1) : 0 ≤ loss Q fl i := peak_nn ..

theorem atTime_nn (Q : Box) (fl : FreeList) (t : ℝ) : 0 ≤ atTime Q fl t :=
  Finset.sum_nonneg fun i _ => by split <;> first | exact loss_nn .. | exact le_rfl

theorem at_free (Q : Box) (ht : StrictMono fl.2.1) (i : Fin fl.1) :
    atTime Q fl (fl.2.1 i) = loss Q fl i := by
  unfold atTime
  simp only [ht.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem at_cap (h : ∀ i, fl.2.1 i ∉ slots Q) (m : x ∈ slots Q) :
    atTime Q fl x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (show fl.2.1 i ≠ x from fun e => h i (e.symm ▸ m))

theorem free_pair (hq : 0 < q) (g : q ≤ gap Q.s) (ht : StrictMono fl.2.1)
    {i j : Fin fl.1} (e : fl.2.1 i < fl.2.1 j) :
    logp (q/(fl.2.1 j-fl.2.1 i)) ≤ atTime Q fl (fl.2.1 j) := by
  rw [at_free Q ht]
  obtain ⟨u,v⟩ := prev_between ht (ht.lt_iff_lt.mp e) Q.t0
  exact (gap_cmp hq g (sub_pos.mpr v) (sub_le_sub_left u _)).trans (incoming ..)

theorem mixed_pair (hq : 0 < q) (g : q ≤ gap Q.s) (ht : StrictMono fl.2.1)
    {i : Fin fl.1} {c : ℝ} (m : c ∈ slots Q) (h : c ≠ fl.2.1 i) :
    logp (q/|fl.2.1 i-c|) ≤ atTime Q fl (fl.2.1 i) := by
  rw [at_free Q ht]
  have a := abs_pos.mpr (sub_ne_zero.mpr h.symm)
  exact (gap_cmp hq g a le_rfl).trans (from_cap m _ _ _)

def clockCost (Q R : Box) (fl : FreeList) := ((marks R fl).map (loss Q fl)).sum

theorem gap_total (ok : Valid Q lam G fl) (hr : RankOk rk) (n : narrow R G)
    (ht : StrictMono fl.2.1) (av : ∀ i, fl.2.1 i ∉ slots Q)
    (m : ∀ t ∈ times rk R G, t ∈ slots Q) (hq : 0 < q) (g : q ≤ gap Q.s) (sd : q ≤ sep R) :
    ((gaps (recd rk Q lam G fl R).clock).map fun d => logp (q/d)).sum ≤ 2 * clockCost Q R fl := by
  rw [clock_eq ok]
  refine (charge_sorted (atTime_nn Q fl) ?_).trans (le_of_eq ?_)
  · intro x hx y hy e
    rcases List.mem_append.mp hx with a|a <;> rcases List.mem_append.mp hy with b|b
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      exact (free_pair hq g ht e).trans (le_add_of_nonneg_left (atTime_nn ..))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
      have r := mixed_pair hq g ht (m _ b) e.ne'
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr e)] at r
      exact r.trans (le_add_of_nonneg_right (atTime_nn ..))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
      have r := mixed_pair hq g ht (m _ a) e.ne
      rw [abs_of_pos (sub_pos.mpr e)] at r
      exact r.trans (le_add_of_nonneg_left (atTime_nn ..))
    · have z := sd.trans (caps_gap hr n b a e.ne')
      rw [abs_of_pos (sub_pos.mpr e)] at z
      rw [no_gap hq z]
      exact add_nonneg (atTime_nn ..) (atTime_nn ..)
  · have z : ((times rk R G).map (atTime Q fl)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hx
      exact at_cap av (m _ mt)
    rw [List.map_append,List.sum_append,z,add_zero,List.map_map]
    simp only [Function.comp_def,at_free Q ht,clockCost]

#print axioms gap_total
end FH.BP
