/-
At one site and one instant, a permutation of projected actions retains the exact ordered action list.
-/
import FH.P84A_Mix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}

open FH.RiskF

variable {U' T' : List Timed}

def fibre (T : List Timed) (x : Site) (t : ℝ) := alx x (fib t T)

theorem sky_chron (T x t) : sky (chron T) x t = fibre T x t := alx_chron _ _ _

theorem fibre_append (T U : List Timed) (x t) :
    fibre (T ++ U) x t = fibre T x t ++ fibre U x t := by
  rw [fibre,fib_append,alx_append]
  rfl

theorem fibre_zero (h : ∀ p ∈ T, ∀ r ∈ p.us, r.x = x → p.t ≠ t) :
    fibre T x t = [] := by
  unfold fibre alx
  rw [List.filter_eq_nil_iff.mpr (fun a ha k => ?_),List.map_nil]
  obtain ⟨r,hr,e⟩ := of_decide_eq_true k
  exact h a (List.mem_of_mem_filter ha) r hr e (of_decide_eq_true (List.mem_filter.mp ha).2)

theorem fibre_site (s : Separate T) (p : T.Perm U) (x : Site) (t : ℝ) :
    fibre T x t = fibre U x t := by
  have h : (fibre U x t).Perm (fibre T x t) := ((p.symm.filter _).filter _).map _
  have a : (fibre T x t).Pairwise (fun _ _ => False) := by
    unfold fibre alx
    refine List.pairwise_map.mpr ?_
    refine (((s.dst x).filter (fun a => decide (a.t = t))).filter _).imp_of_mem
      (fun {u v} hu hv ne => ?_)
    obtain ⟨m,n⟩ := List.mem_filter.mp hu
    obtain ⟨r,q⟩ := List.mem_filter.mp hv
    exact ne (of_decide_eq_true n) (of_decide_eq_true q)
      ((of_decide_eq_true (List.mem_filter.mp m).2).trans (of_decide_eq_true (List.mem_filter.mp r).2).symm)
  generalize fibre T x t = Z at *
  match Z,a,h with
  | [], _, h => exact h.eq_nil.symm
  | [_], _, h => exact (List.perm_singleton.mp h).symm
  | _::_::_, e, _ => exact ((List.pairwise_cons.mp e).1 _ List.mem_cons_self).elim

theorem fibre_tv (s : Separate T) (x : Site) (t : ℝ) :
    fibre T x t = ((TV (chron T) x).filter fun q => decide (q.1=t)).map fun q =>
      (q.1,[(⟨x,q.2.1,q.2.2.1⟩ : Unit1)],q.2.2.2) := by
  rw [← sky_chron,sky,alx,List.filter_map,List.filter_filter]
  have h := list_TV (s.chr.one x) ({t} : Set ℝ)
  simp only [Set.mem_singleton_iff] at h
  refine Eq.trans ?_ h
  congr 1
  refine List.filter_congr fun a _ => ?_
  rw [Bool.eq_iff_iff]
  simp

theorem same_fibre (s : Separate T) (k : Separate U)
    (h : ∀ q : En, q.1 = t → (q ∈ TV (chron T) x ↔ q ∈ TV (chron U) x)) :
    fibre T x t = fibre U x t := by
  rw [fibre_tv s,fibre_tv k]
  refine congrArg _ (R4.Srt.eq ((s.srt _).filter _) ((k.srt _).filter _) (fun q => ?_))
  rw [List.mem_filter,List.mem_filter]
  exact and_congr_left (fun p => h q (of_decide_eq_true p))

theorem Internal.zero (u : Internal V U) (e : ¬FH.RiskF.inside V x t) : fibre U x t = [] :=
  fibre_zero fun _ hp _ hr ex et => e ⟨ex ▸ (u _ hp).2 _ hr,et ▸ (u _ hp).1⟩

namespace Projection
variable (pr : Projection d J V K L T U) (p : Place d J V)
include pr p

theorem event (x : Site) (t : ℝ) :
    sky (opening d J V T) x t = fibre (rest d J V K L) x t ++ fibre U x t := by
  rw [opening,sky_chron,fibre_site (pr.valid.opened p) pr.perm,fibre_append]

theorem outside (e : ¬FH.RiskF.inside V x t) :
    sky (opening d J V T) x t = fibre (rest d J V K L) x t := by
  rw [pr.event p,pr.inside.zero e,List.append_nil]

theorem mirror (pr' : Projection d J V K L T' U') :
    Mirror V (opening d J V T) (opening d J V T') :=
  fun _ _ e => (pr.outside p e).trans (pr'.outside p e).symm

end Projection

#print axioms fibre_zero
#print axioms fibre_site
#print axioms fibre_tv
#print axioms same_fibre
#print axioms Internal.zero
#print axioms Projection.event
#print axioms Projection.mirror
end FH.P84A
