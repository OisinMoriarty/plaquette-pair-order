/-
FH.BP_Cost. Finite sums for the wall count and short-gap penalty at each placement.
-/
import FH.BP_Cross
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {u C : ℝ} {Q R : Box} {G : Graph} {fl : FreeList}

def inside (Q : Box) (G : Graph) := Finset.univ.filter (Full Q G)

theorem count_eq (h : Room Q R) (g : FH.GraphOk Q G) :
    (countX R G:ℝ) = ∑ i ∈ inside Q G, bad (¬ Crossing R G i) := by
  have k : (inside Q G).filter (Crossing R G) = Finset.univ.filter (Crossing R G) := by
    ext i
    simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_right_of_imp (h.full g)
  rw [countX,← k,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases t : Crossing R G i <;> simp [t,bad]

theorem moves_eq (Q R : Box) (fl : FreeList) :
    ((marks R fl).map (tax Q fl)).sum =
      ∑ i, tax Q fl i * bad (¬ hit R (fl.2.1 i) (fl.2.2 i)) := by
  let X := fun i => hit R (fl.2.1 i) (fl.2.2 i)
  have a : ∀ l : List (Fin fl.1),
      ((l.filter fun i => decide (X i)).map (tax Q fl)).sum =
      (l.map fun i => tax Q fl i * bad (¬ X i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases k : X i
      · rw [List.filter_cons_of_pos (by simpa using k),List.map_cons,List.sum_cons,ih,
          List.map_cons,List.sum_cons]
        simp [bad,k]
      · rw [List.filter_cons_of_neg (by simpa using k),ih,List.map_cons,List.sum_cons]
        simp [bad,k]
  unfold marks
  rw [a,← List.ofFn_eq_map,List.sum_ofFn]

theorem burden_nonneg (Q R : Box) (G : Graph) (fl : FreeList) : 0 ≤ burden Q R G fl := by
  rw [burden,moves_eq]
  exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (tax_nn ..) (bad_nonneg _))

theorem price_le (cp : Cheap Q G C fl) :
    (nFull Q G:ℝ) + ∑ i, tax Q fl i ≤ 4*C*Q.s^3 := by
  have p := cp.2.2
  simp only [bill,sumPeak] at p
  simp only [tax,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,loss]
  linarith only [p,Nat.cast_nonneg (α:=ℝ) (nFull Q G),Nat.cast_nonneg (α:=ℝ) fl.1]

theorem cost_bound (hu : 0 < u) (ph : Phase) (z : V3)
    (room : ∀ v ∈ shifts u, Room Q (cand ph z u v))
    (g : FH.GraphOk Q G) (cp : Cheap Q G C fl) :
    Bound u (4*C*Q.s^3*(24576/u)) (fun v => burden Q (cand ph z u v) G fl) := by
  have a := sum_bound (inside Q G)
    (price:=fun _ => 24576/u) (cost:=fun i v => bad (¬ Crossing (cand ph z u v) G i))
    (fun i _ => miss_edge hu ph z g i)
  have b := sum_bound Finset.univ
    (price:=fun i => tax Q fl i*(24576/u))
    (cost:=fun i v => tax Q fl i * bad (¬ hit (cand ph z u v) (fl.2.1 i) (fl.2.2 i)))
    (fun i _ => Bound.smul (miss_event hu ph z (fl.2.1 i) (fl.2.2 i)) (tax_nn ..))
  rw [Finset.sum_const,nsmul_eq_mul] at a
  rw [← Finset.sum_mul] at b
  have e := a.add b
  rw [← add_mul] at e
  refine (e.raise (mul_le_mul_of_nonneg_right (price_le cp) (by positivity))).mono ?_
  intro v hv
  rw [burden,count_eq (room v hv) g,moves_eq]
#print axioms cost_bound

end FH.BP
