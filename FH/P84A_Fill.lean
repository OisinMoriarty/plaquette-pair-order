/-
Cutting and rejoining on the marked torus. For either graph the initial word is restored uniquely from the rotated index.
-/
import FH.P84A_Template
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
variable {i i' j : PA.KT d} {B : FHG.Graph} {N : List Timed}

namespace TemplateT
variable (z : TemplateT d J V G L j)

theorem seen_of (h : LocalCut d J V rk G A H K) (r : Projection d J V K L T U)
    (v : Indexed d J V T i j) :
    z.Seen T i (chron (innerActs d J V L U)) :=
  ⟨v,r.valid,r.mirror h.place (z.prior h),fun _ hx => r.middle h.place (z.outer h) hx,
    fun _ hx => r.off hx⟩

namespace Seen
variable {z : TemplateT d J V G L j} (s : z.Seen T i N)
include s

theorem driven (p : Place d J V) :
    Driven p.frame (opening d J V T) (perW j) (perW j) :=
  s.indexed.driven p s.regular

theorem lo (h : LocalCut d J V rk G A H K) :
    wordAt (perW j) (opening d J V T) V.t0 = z.start :=
  s.mirror.lo (chron_so _) (chron_so _) (s.driven h.place) (z.drive h) h.place.sub.1

theorem hi (h : LocalCut d J V rk G A H K) :
    wordAt (perW j) (opening d J V T) V.t1 = z.stop :=
  s.mirror.hi (chron_so _) (chron_so _) (s.driven h.place) (z.drive h) h.place.sub.1

theorem local_run (h : LocalCut d J V rk G A H K) :
    Driven V N z.start z.stop := by
  let Y : Word := fun x => if x ∈ V.sites then z.stop x else z.start x
  refine ⟨Y,(run_ch _ _ _).mpr (fun x => ?_),fun _ hx => if_pos hx⟩
  by_cases hx : x ∈ V.sites
  · rw [s.middle x hx,show Y x = z.stop x from if_pos hx,← s.lo h,← s.hi h]
    exact (s.driven h.place).mid (chron_so _) (s.mirror.symm.still (z.still h)) hx
  rw [s.off x hx,show Y x = z.start x from if_neg hx]
  rfl

end Seen

theorem cut (h : LocalCut d J V rk G A H K) (g : Based d J B)
    (a : (physical B).Perm (K ++ U.map (reduceTimed d J))) (u : Internal V U)
    (m : MixT d J V L I ℓ) (f : Generic J V B ℓ) (v : Ready d J V B ℓ i j) :
    z.Fits U I ∧ z.Seen (base B ℓ) i (restricted d J V L U I) := by
  have s := z.seen_of h (m.project h.place g a u f v.1) v.2
  exact ⟨⟨((m.legal_iff h.place.pos).mp v.1).2,s.local_run h⟩,s⟩

theorem join (h : LocalCut d J V rk G A H K) (g : Based d J B)
    (a : (physical B).Perm (K ++ U.map (reduceTimed d J))) (u : Internal V U)
    (m : MixT d J V L I ℓ) (f : Generic J V B ℓ) (v : z.Fits U I) :
    ∃! i, Ready d J V B ℓ i j := by
  have ok := (m.legal_iff h.place.pos).mpr ⟨(z.outer h).ok,v.1⟩
  have r := m.project h.place g a u f ok
  have k := (z.prior h).mirror h.place r
  have w := k.join (chron_so _) (chron_so _) (z.drive h) (z.still h) (by
    intro x hx
    rw [← r.middle h.place (z.outer h) hx]
    obtain ⟨y,b,c⟩ := v.2
    exact ((run_ch _ _ _).mp b x).trans (congrArg some (c x hx)))
  obtain ⟨i,s,k⟩ := restore_index h.place r.valid (h.place.close w)
  exact ⟨i,⟨ok,s⟩,fun i' h' => k i' h'.2⟩

theorem forward (h : LocalCut d J V rk G A H K) (m : MixT d J V L I ℓ)
    (f : Generic J V G ℓ) (v : Ready d J V G ℓ i j) :
    Valid V z.bare (FH.T.tG A) I ∧
      z.Seen (base G ℓ) i (events z.bare V (FH.T.tG A) I) := by
  rw [z.before_iff,z.bare_events]
  exact z.cut h h.old h.before (interior_in _ _) m f v

theorem backward (h : LocalCut d J V rk G A H K) (m : MixT d J V L I ℓ)
    (f : Generic J V H ℓ) (v : Valid V (z.wall rk A) FH.Graph.empty I) :
    ∃! i, Ready d J V H ℓ i j ∧
      z.Seen (base H ℓ) i (events (z.wall rk A) V FH.Graph.empty I) := by
  obtain ⟨i,r,k⟩ := z.join h h.new h.after h.caps m f (z.after_iff.mp v)
  rw [z.wall_events]
  exact ⟨i,⟨r,(z.cut h h.new h.after h.caps m f r).2⟩,fun i' h' => k i' h'.1⟩

theorem before (h : LocalCut d J V rk G A H K) (m : MixT d J V L I ℓ)
    (f : Generic J V G ℓ) :
    Valid V z.bare (FH.T.tG A) I ↔ ∃! i, Ready d J V G ℓ i j := by
  rw [z.before_iff]
  exact ⟨z.join h h.old h.before (interior_in _ _) m f,
    fun e => (z.cut h h.old h.before (interior_in _ _) m f e.exists.choose_spec).1⟩

theorem after (h : LocalCut d J V rk G A H K) (m : MixT d J V L I ℓ)
    (f : Generic J V H ℓ) :
    Valid V (z.wall rk A) FH.Graph.empty I ↔ ∃! i, Ready d J V H ℓ i j := by
  rw [z.after_iff]
  exact ⟨z.join h h.new h.after h.caps m f,
    fun e => (z.cut h h.new h.after h.caps m f e.exists.choose_spec).1⟩

end TemplateT

#print axioms TemplateT.seen_of
#print axioms TemplateT.Seen.local_run
#print axioms TemplateT.cut
#print axioms TemplateT.join
#print axioms TemplateT.forward
#print axioms TemplateT.backward
#print axioms TemplateT.before
#print axioms TemplateT.after
end FH.P84A
