/-
The exact ordered restriction of marked torus actions to the active cylinder, with ordinary RF half-action conventions.
-/
import FH.P84A_Crossings
import FH.RF_Filling
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskF

def innerActs (d J : ℕ) (V : Box) (L : List Ev) (U : List Timed) :=
  (halvesT d J V L).map toT ++ U

theorem Internal.append (t : Internal V T) (u : Internal V U) : Internal V (T ++ U) :=
  fun _ h => (List.mem_append.mp h).elim (t _) (u _)

theorem Internal.off (s : Internal V T) (hx : x ∉ V.sites) :
    alx x (chron T) = [] := by
  unfold alx
  rw [List.filter_eq_nil_iff.mpr (fun q hq e => ?_),List.map_nil]
  obtain ⟨r,hr,eq⟩ := of_decide_eq_true e
  exact hx (eq ▸ (s q ((chron_perm _).mem_iff.mp hq)).2 _ hr)

theorem mid_time (V : Box) (x : Site) (T : List Timed) (t : ℝ) :
    (mid V x T).filter (fun q => decide (q.1=t)) =
      if V.t0 < t ∧ t < V.t1 then sky T x t else [] := by
  rw [mid,List.filter_comm]
  have k : ∀ q ∈ sky T x t, q.1 = t := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  change (sky T x t).filter _ = _
  split
  next h => exact List.filter_eq_self.mpr (fun q hq => decide_eq_true (by rw [k _ hq]; exact h))
  next h => exact List.filter_eq_nil_iff.mpr (fun q hq e => h (k _ hq ▸ of_decide_eq_true e))

namespace Projection
variable (r : Projection d J V K L T U)
include r

theorem internal : Internal V (innerActs d J V L U) :=
  (half_internal _ _ _ _).append r.inside

theorem off (hx : x ∉ V.sites) : alx x (chron (innerActs d J V L U)) = [] :=
  r.internal.off hx

theorem middle (p : Place d J V) (b : External d J V K L) (hx : x ∈ V.sites) :
    alx x (chron (innerActs d J V L U)) = mid V x (opening d J V T) := by
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x)
    ((alx_sorted (chron_so _) x).filter _) fun t => ?_
  change sky (chron (innerActs d J V L U)) x t =
    (mid V x (opening d J V T)).filter fun q => decide (q.1=t)
  rw [sky_chron,mid_time]
  split
  next h =>
    rw [innerActs,fibre_append,r.event p,b.core p hx h]
  next h =>
    exact r.internal.zero (fun k => h k.2)

end Projection

namespace LocalCut
variable (h : LocalCut d J V rk G A H K)
include h

theorem prior (m : MixT d J V L I ℓ) (f : Generic J V G ℓ) (ok : legal d ℓ) :
    Projection d J V K L (base G ℓ) (interior V A ++ I.map tmE) :=
  m.project h.place h.old h.before (interior_in _ _) f ok

theorem later (m : MixT d J V L I ℓ) (f : Generic J V H ℓ) (ok : legal d ℓ) :
    Projection d J V K L (base H ℓ) (capping rk V A ++ I.map tmE) :=
  m.project h.place h.new h.after h.caps f ok

end LocalCut

#print axioms Internal.off
#print axioms mid_time
#print axioms Projection.internal
#print axioms Projection.off
#print axioms Projection.middle
#print axioms LocalCut.prior
#print axioms LocalCut.later
end FH.P84A
