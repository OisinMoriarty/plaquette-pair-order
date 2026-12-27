/-
FH.BP_Counts. A single budget on a placement controls both station counts and the short-gap test. The small-count condition puts the cap ranks in range.
-/
import FH.BP_GapCharge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {fl : FreeList} {G : Graph} {lam : Record} {rk : RankRule}
    {P : Params} {H : ℝ≥0∞}

def countX (R : Box) (G : Graph) := (Finset.univ.filter (Crossing R G)).card
def tax (Q : Box) (fl : FreeList) (i : Fin fl.1) := 1 + 2 * loss Q fl i
theorem tax_nn (Q : Box) (fl : FreeList) (i : Fin fl.1) : 0 ≤ tax Q fl i := by
  unfold tax;linarith [loss_nn Q fl i]

def burden (Q R : Box) (G : Graph) (fl : FreeList) : ℝ :=
  countX R G + ((marks R fl).map (tax Q fl)).sum

theorem burden_eq (Q R : Box) (G : Graph) (fl : FreeList) :
    burden Q R G fl = countX R G + ((marks R fl).length:ℝ) + 2 * clockCost Q R fl := by
  unfold burden clockCost
  induction (marks R fl) with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,tax]
    linarith

theorem clockCost_nn (Q R : Box) (fl : FreeList) : 0 ≤ clockCost Q R fl := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact loss_nn ..

theorem burden_counts (Q R : Box) (G : Graph) (fl : FreeList) :
    (countX R G:ℝ) + (marks R fl).length ≤ burden Q R G fl := by
  rw [burden_eq];linarith [clockCost_nn Q R fl]

theorem burden_nn (Q R : Box) (G : Graph) (fl : FreeList) : 0 ≤ burden Q R G fl :=
  (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (burden_counts ..)

theorem acts_len (rk : RankRule) (Q R : Box) (lam : Record) (G : Graph) (fl : FreeList) :
    (recd rk Q lam G fl R).acts.length = countX R G + (marks R fl).length := by
  have e := congrArg List.length (all_half_times R fl)
  simp only [List.length_map] at e
  change (halves R fl ++ capsOf rk R G).length = _
  rw [List.length_append,e,W.capsOf_len,add_comm]
  rfl

theorem narrow_of (h : burden Q R G fl ≤ R.s^(2+P.σ)) (s : P.σ ≤ 1) (r : 1 ≤ R.s) :
    narrow R G := by
  have u : R.s^(2+P.σ) ≤ R.s^3 := by
    rw [show R.s^3 = R.s^(3:ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le r (by linarith)
  have e : (countX R G:ℝ) ≤ (Ms R.s:ℝ) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ((burden_counts Q R G fl).trans
      (h.trans (u.trans (ms_lower _))))
  exact Nat.cast_le.mp e

theorem counts (h : burden Q R G fl ≤ R.s^(2+P.σ)) (s : 0 ≤ P.σ) (r : 1 ≤ R.s)
    (lat : R.OnLattice) (wf : WellFormed R (recd rk Q lam G fl R)) :
    test2 P (tol₀ P) R (recd rk Q lam G fl R) := by
  have g := sum_KP lat wf (candRec_added ..) (lastLevel P.B R.s)
  have a : (∑ T ∈ tilesAt (lastLevel P.B R.s), KP R (recd rk Q lam G fl R) T) =
      (recd rk Q lam G fl R).acts.length := by exact_mod_cast g
  unfold test2
  rw [a,acts_len,Nat.cast_add]
  simp only [tol₀,one_mul]
  exact ((burden_counts ..).trans h).trans (Real.rpow_le_rpow_of_exponent_le r (by linarith))

#print axioms counts
#print axioms narrow_of
end FH.BP
