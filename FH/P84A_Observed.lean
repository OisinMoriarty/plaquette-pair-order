/-
Exact occupation decomposition, interior and exterior read identities in the original lifted histories.
-/
import FH.P84A_Fill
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
variable {X : Finset Cell}

def auxO (z : TemplateT d J V G L j) :=
  occupied d J (base G z.whole) z.original - occupation V (perW j) z.ref

def reference (z : TemplateT d J V G L j) :=
  liftH d J (perW z.original) (base G z.whole)

namespace Seen
variable {z : TemplateT d J V G L j} (s : z.Seen T i N)
  (h : LocalCut d J V rk G A H K)
include s h

theorem current (e : So' Timed.t N) :
    ∀ x ∈ V.sites, ∀ t, V.t0 < t → t < V.t1 →
      wordAt z.start N t x = wordAt (perW j) (opening d J V T) t x := by
  intro x hx t a b
  exact piece_word (chron_so _) e (s.indexed.forward h.place s.regular) (ends V)
    (u:=z.start) (fun x _ => congrFun (s.lo h).symm x) s.middle s.off hx a.le b

theorem occ (e : So' Timed.t N) :
    occupied d J T i = z.auxO + occupation V z.start N := by
  have ext := s.mirror.occ (chron_so _) (chron_so _) (s.driven h.place) (z.drive h) h.place.sub
  have a : z.auxO = remainderO h.place.frame V (perW j) z.ref := by
    rw [auxO,remainderO,← z.valid.2.occ h.place (z.prior h).valid]
    rfl
  rw [← s.indexed.occ h.place s.regular,a,← ext,remainderO,same_occ (s.current h e),sub_add_cancel]

theorem inner_word (e : So' Timed.t N) (hx : x ∈ V.sites) (ht : V.t0 < t ∧ t < V.t1) :
    wordAt (perW i) (liftH d J (perW i) T).acts t x = wordAt z.start N t x :=
  (s.indexed.lifted h.place s.regular hx ⟨ht.1.le,ht.2.le⟩).trans
    (s.current h e x hx t ht.1 ht.2).symm

theorem faces (hx : x ∈ V.sites) :
    wordAt (perW i) (liftH d J (perW i) T).acts V.t0 x = z.start x ∧
    wordAt (perW i) (liftH d J (perW i) T).acts V.t1 x = z.stop x :=
  ⟨(s.indexed.lifted h.place s.regular hx ⟨le_rfl,(ends V).le⟩).trans (congrFun (s.lo h) _),
    (s.indexed.lifted h.place s.regular hx ⟨(ends V).le,le_rfl⟩).trans (congrFun (s.hi h) _)⟩

theorem inner_agree (e : So' Timed.t N) (r : Str V X) :
    AgreeOn X (liftH d J (perW i) T) ⟨z.start,N⟩ := by
  have a := s.indexed.read_inner h.place s.regular r
  have b : AgreeOn X ⟨perW j,opening d J V T⟩ ⟨z.start,N⟩ :=
    piece_agree (chron_so _) e (s.indexed.forward h.place s.regular) (ends V)
      (fun x _ => congrFun (s.lo h).symm x) s.middle s.off r
  intro q hq
  exact ⟨fun t ht => ((a q hq).1 t ht).trans ((b q hq).1 t ht), (a q hq).2.trans (b q hq).2⟩

theorem outside_word (hx : winS d x) (ht : covered J t) (r : remote d J V x t) :
    wordAt (perW i) (liftH d J (perW i) T).acts t x =
      wordAt z.reference.w z.reference.acts t x :=
  outer_word h.place s.regular (z.prior h).valid s.indexed z.valid.2 s.mirror hx ht r

theorem outside_agree (onX : ∀ q ∈ X, winS d q.1 ∧
    ∀ t ∈ cellTime q.2, covered J t ∧ remote d J V q.1 t) :
    AgreeOn X (liftH d J (perW i) T) z.reference :=
  outer_agree h.place s.regular (z.prior h).valid s.indexed z.valid.2 s.mirror onX

end Seen
end TemplateT

#print axioms TemplateT.Seen.current
#print axioms TemplateT.Seen.occ
#print axioms TemplateT.Seen.inner_word
#print axioms TemplateT.Seen.faces
#print axioms TemplateT.Seen.inner_agree
#print axioms TemplateT.Seen.outside_word
#print axioms TemplateT.Seen.outside_agree
end FH.P84A
