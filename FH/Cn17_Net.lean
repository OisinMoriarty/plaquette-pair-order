/-
FH.Cn17_Net. Exact net-count cancellation on an inner box in the absence of source nodes and free pins.
-/
import FH.Cn17_Prescribed
import FH.Cn17_Halves
import FH.BP_Record
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {fl : FreeList} {G : Graph} {lam : Record}

theorem net_ok (h : sub Q R) (f : fresh R G) (p : NoWall R lam)
    (hg : FH.GraphOk Q G) (ok : Valid Q lam G fl) (avoid : ∀ i, fl.2.1 i ≠ R.t1)
    (ns : nSrc Q G = 0) (np : ∀ i, (fl.2.2 i).isPin = false)
    (rk : RankRule) : netCount R (recd rk Q lam G fl R) = 0 := by
  obtain ⟨ok,v,run⟩ := ok
  have u := track_dn R run
  rw [List.map_append,List.sum_append,pres_dn h f p hg ns rk] at u
  have d := all_halves_dn ok np avoid
  unfold netCount sumDn
  dsimp only [recd,candRec,MHist.word,MHist.pres,Bool.false_eq_true,if_false]
  rw [List.map_append,List.sum_append]
  exact sub_eq_zero.mpr (u.trans ((congrArg (_ + ·) d).trans (add_comm ..)))


theorem balance (h : sub Q R) (f : fresh R G) (p : NoWall R lam)
    (hg : FH.GraphOk Q G) (ok : Valid Q lam G fl) (avoid : ∀ i, fl.2.1 i ≠ R.t1)
    (rk : RankRule) : netParity R (recd rk Q lam G fl R) = 0 := by
  obtain ⟨ok,v,run⟩ := ok
  have u := track R run
  rw [List.map_append,List.sum_append,noWall_par h f p hg rk] at u
  have d := all_halves_par ok avoid
  unfold netParity
  dsimp only [recd,candRec,MHist.word,MHist.pres,Bool.false_eq_true,if_false]
  rw [List.map_append,List.sum_append]
  exact sub_eq_zero.mpr (u.trans ((congrArg (_ + ·) d).trans (add_comm ..)))

#print axioms net_ok
#print axioms balance
end FH.E17
