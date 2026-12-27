/-
Per-site track of the chronological merge. The inserted list need not be
simple. At each clock its original order, including any ties, is retained.
-/
import FH.Clip_Base
open FH.R4 FH.HX.Cu FH.HX.Sh
noncomputable section
namespace FH.RiskH.Clip
open Classical
variable {Q : Box} {lam : Record} {h : History} {l : List Timed}
  {x : Site} {t : ℝ} {a : Timed}

def early (Q : Box) (L : List Al) := L.filter fun p => decide (p.1 ≤ Q.t0)
def late (Q : Box) (L : List Al) := L.filter fun p => decide (Q.t1 < p.1)
def atT (t : ℝ) (L : List Al) := L.filter fun p => decide (p.1 = t)

theorem clock (x : Site) (t : ℝ) (a b : List Timed) :
    atT t (alx x (chron (a ++ b))) =
      atT t (alx x a) ++ atT t (alx x (chron b)) := by
  unfold atT
  rw [alx_chron,alx_chron,fib_append,alx_append]
  rw [fib,alx_filter x a (fun r => decide (r = t))]

theorem local_in (u : InBox Q l) (x : Site) :
    ∀ p ∈ alx x (chron l), Q.t0 < p.1 ∧ p.1 < Q.t1 := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  have a' := u a ((FH.R4.chron_perm l).mem_iff.mp (List.mem_filter.mp ha).1)
  exact ⟨a'.1,a'.2.1⟩

theorem local_off (u : InBox Q l) (hx : x ∉ Q.sites) : alx x (chron l) = [] := by
  unfold alx
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro a ha
    rw [decide_eq_true_eq]
    rintro ⟨v,hv,rfl⟩
    exact hx ((u a ((FH.R4.chron_perm l).mem_iff.mp ha)).2.2 v hv)

theorem off (u : InBox Q l) (z : So' Timed.t h.acts) (hx : x ∉ Q.sites) :
    alx x (chron ((outer Q h).acts ++ l)) = alx x h.acts := by
  refine fibg_ext _ (alx_sorted (chron_so _) _) (alx_sorted z _) (fun t => ?_)
  change atT t _ = atT t _
  rw [clock,local_off u hx]
  have v : alx x (outer Q h).acts = alx x h.acts := by
    rw [outer,list]
    simp [hit,hx]
  rw [v]
  simp [atT]

theorem shell (z : So' Timed.t h.acts) (hx : x ∈ Q.sites) :
    alx x (outer Q h).acts = early Q (alx x h.acts) ++ late Q (alx x h.acts) := by
  have hh : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  rw [outer,list]
  let L := alx x h.acts
  let S := fun p : Al => decide (¬ hit Q x p.1)
  change L.filter S = _
  rw [split_at Prod.fst ((alx_sorted z x).filter S) Q.t0,List.filter_filter,List.filter_filter]
  apply congrArg₂ List.append
  · refine List.filter_congr fun p _ => ?_
    by_cases t : p.1 ≤ Q.t0
    · simp [S,hit,hx,t,t.not_gt]
    · simp [t]
  · refine List.filter_congr fun p _ => ?_
    by_cases t : Q.t0 < p.1
    · simp [S,hit,hx,t]
    · simp [t,(not_lt.mpr ((not_lt.mp t).trans hh.le))]

theorem middle_sort (u : InBox Q l) (z : So' Timed.t h.acts) (x : Site) :
    So' Prod.fst (early Q (alx x h.acts) ++ alx x (chron l) ++ late Q (alx x h.acts)) := by
  have L : ∀ p ∈ early Q (alx x h.acts), p.1 ≤ Q.t0 := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have R : ∀ p ∈ late Q (alx x h.acts), Q.t1 < p.1 := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have A := local_in u x
  have hh : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨(alx_sorted z x).filter _,
    alx_sorted (chron_so l) x,fun p hp q hq => (L p hp).trans (A q hq).1.le⟩,
      (alx_sorted z x).filter _,?_⟩
  intro p hp q hq
  rcases List.mem_append.mp hp with h|h
  · exact (L p h).trans (hh.trans (R q hq)).le
  · exact ((A p h).2.trans (R q hq)).le

theorem inside (u : InBox Q l) (z : So' Timed.t h.acts) (hx : x ∈ Q.sites) :
    alx x (chron ((outer Q h).acts ++ l)) =
      early Q (alx x h.acts) ++ alx x (chron l) ++ late Q (alx x h.acts) := by
  refine fibg_ext _ (alx_sorted (chron_so _) _) (middle_sort u z x) (fun t => ?_)
  change atT t _ = atT t _
  rw [clock,shell z hx]
  unfold atT
  simp only [List.filter_append]
  by_cases ht : t ≤ Q.t1
  · have no : (late Q (alx x h.acts)).filter (fun p => decide (p.1 = t)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp hz =>
        let eq : p.1 = t := of_decide_eq_true hz
        (of_decide_eq_true (List.mem_filter.mp hp).2).not_ge (eq.trans_le ht)
    rw [no]
    simp
  · have no : (alx x (chron l)).filter (fun p => decide (p.1 = t)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp hz =>
        let eq : p.1 = t := of_decide_eq_true hz
        ht (eq.symm.trans_le (local_in u x p hp).2.le)
    rw [no]
    simp

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.inside
#print axioms FH.RiskH.Clip.off
