/-
FH.BP_Record. The candidate is well formed and has the required parity, including the actions of graph vertices and free pins.
-/
import FH.BP_Prescribed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {fl : FreeList} {G : Graph} {lam : Record} {rk : RankRule}

abbrev recd (rk : RankRule) (Q : Box) (lam : Record) (G : Graph) (fl : FreeList) (R : Box) :=
  candRec rk ⟨Q,lam,G,fl,false⟩ R

theorem parity_ok (h : sub Q R) (f : fresh R G) (p : noOld R lam)
    (hg : FH.GraphOk Q G) (ok : Valid Q lam G fl) (avoid : ∀ i, fl.2.1 i ≠ R.t1)
    (rk : RankRule) : netParity R (recd rk Q lam G fl R) = 0 := by
  obtain ⟨ok,v,run⟩ := ok
  have u := track R run
  rw [List.map_append,List.sum_append,pres_par h f p hg rk] at u
  have d := all_halves_par ok avoid
  unfold netParity
  dsimp only [recd,candRec,MHist.word,MHist.pres,Bool.false_eq_true,if_false]
  rw [List.map_append,List.sum_append]
  exact sub_eq_zero.mpr (u.trans ((congrArg (_ + ·) d).trans (add_comm ..)))

def narrow (R : Box) (G : Graph) : Prop :=
  (Finset.univ.filter (Crossing R G)).card ≤ Ms R.s

theorem only_caps (ok : Valid Q lam G fl) (rk : RankRule) (R : Box) :
    (recd rk Q lam G fl R).caps = capsOf rk R G := by
  change ((halves R fl ++ capsOf rk R G).filter (fun a => decide (a.kind = .cap))) = _
  rw [List.filter_append]
  have a : (halves R fl).filter (fun a => decide (a.kind = .cap)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [(W.half_ok ok.1 hx).1]
  rw [a,List.nil_append,List.filter_eq_self.2]
  intro x hx
  obtain ⟨i,_,rfl⟩ := W.mem_capsOf hx
  simp [capOf]

theorem clean (ok : Valid Q lam G fl) (hg : U.GraphOk Q G) (hr : RankOk rk)
    (size : narrow R G) (hx : B.Excl R) (hl : 1 < R.len) :
    WellFormed R (recd rk Q lam G fl R) := by
  intro a ha
  rcases List.mem_append.1 (show a ∈ halves R fl ++ capsOf rk R G from ha) with ha | ha
  · obtain ⟨k,s,t0,t1,f,d,ft,r⟩ := W.half_ok ok.1 ha
    refine ⟨s,t0,t1,fun _ => ⟨f,d⟩,fun _ => ?_⟩
    revert f r ft
    cases a.f <;> intro f ft r <;> simp only [faceFoot] at ft <;> first | exact ⟨ft, fun _ => r⟩ | exact ft
  · obtain ⟨e,hc,rfl⟩ := W.mem_capsOf ha
    obtain ⟨k,s,ft,_,tt⟩ := W.cap_ok hg.toGraphOk hg.base hc ((hr R G size).1 e hc).2
    obtain ⟨t0,t1⟩ := tt hx hl
    refine ⟨s,t0,t1,fun h => (by rw [k] at h;exact absurd h (by decide)),fun _ => ?_⟩
    revert ft
    cases (capOf rk R G e).f <;> intro ft <;> simp only [faceFoot] at ft <;>
      first | exact ⟨ft,fun h => (by rw [k] at h;exact absurd h (by decide))⟩ | exact ft

#print axioms parity_ok
#print axioms clean
end FH.BP
