/-
FH.BP_Pairs. Each ordinary time can contribute to two short gaps. The upper bound uses a charge per clock entry and keeps the chronological ordering explicit.
-/
import FH.BP_Clocks
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {q p : ℝ} {l : List ℝ} {f : ℝ → ℝ}

def adjacentSum (q : ℝ) (l : List ℝ) :=
  (((l.zip l.tail).map fun z => z.2-z.1).map fun g => logp (q/g)).sum

theorem charge_pairs (s : l.Pairwise (· ≤ ·)) (nn : ∀ x, 0 ≤ f x)
    (pair : ∀ x ∈ l, ∀ y ∈ l, x < y → logp (q/(y-x)) ≤ f x + f y) :
    adjacentSum q l ≤ (l.map f).sum + (l.tail.map f).sum := by
  induction l with
  | nil => simp [adjacentSum]
  | cons x l ih =>
    cases l with
    | nil => simp [adjacentSum,nn x]
    | cons y l =>
      obtain ⟨k,m⟩ := List.pairwise_cons.mp s
      have h := ih m (fun a ha b hb => pair a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
      have e : logp (q/(y-x)) ≤ f x+f y := by
        rcases (k y (by simp)).eq_or_lt with rfl|lt
        · simpa [logp] using add_nonneg (nn x) (nn x)
        exact pair x (by simp) y (by simp) lt
      have t : adjacentSum q (x::y::l) = logp (q/(y-x)) + adjacentSum q (y::l) := by
        simp [adjacentSum,List.zip]
      rw [t]
      simp only [List.map_cons,List.sum_cons,List.tail_cons] at h ⊢
      linarith

theorem charge_sorted (nn : ∀ x, 0 ≤ f x)
    (pair : ∀ x ∈ l, ∀ y ∈ l, x < y → logp (q/(y-x)) ≤ f x + f y) :
    ((gaps l).map fun g => logp (q/g)).sum ≤ 2*(l.map f).sum := by
  let v := l.mergeSort (fun a b => decide (a ≤ b))
  have s : v.Pairwise (· ≤ ·) := List.sorted_mergeSort' _ _
  have p : v.Perm l := List.mergeSort_perm _ _
  have e : (v.tail.map f).sum ≤ (v.map f).sum := by
    cases v with
    | nil => exact le_rfl
    | cons x l => simp only [List.tail_cons,List.map_cons,List.sum_cons]; exact le_add_of_nonneg_left (nn x)
  refine (charge_pairs s nn (fun x hx y hy => pair x (p.mem_iff.mp hx) y (p.mem_iff.mp hy))).trans ?_
  linarith only [e,(p.map f).sum_eq]

theorem gap_cmp {u v : ℝ} (hq : 0 < q) (hp : q ≤ p) (hu : 0 < u) (hv : u ≤ v) :
    logp (q/v) ≤ logp (p/u) :=
  max_le_max le_rfl (Real.log_le_log (div_pos hq (hu.trans_le hv))
    ((div_le_div_of_nonneg_left hq.le hu hv).trans (div_le_div_of_nonneg_right hp hu.le)))

theorem no_gap {u : ℝ} (hq : 0 < q) (h : q ≤ u) : logp (q/u) = 0 := by
  have p := hq.trans_le h
  exact max_eq_left (Real.log_nonpos (by positivity) ((div_le_one p).mpr h))

#print axioms charge_sorted
end FH.BP
