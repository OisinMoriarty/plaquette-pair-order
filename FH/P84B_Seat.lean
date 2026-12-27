/-
Local reading of a torus history in a box that embeds. Only the exterior and
the old interior are needed, so there is no bound on the number of caps.
-/
import FH.P84T_Votes
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.RiskH.Translate hiding sites
open FHG.Anchor (Inner)
open FH.P84A
open FH.RiskF
variable {d J : ℕ} {V R : Box} {G A : FHG.Graph} {K : List Timed}
  {L I ℓ : List Ev} {i j : PA.KT d}

structure Seat (d J : ℕ) (V : Box) (G A : FHG.Graph) (K : List Timed) : Prop where
  place : P84A.Place d J V
  old : Based d J G
  before : (physical G).Perm (K ++ (interior V A).map (reduceTimed d J))
  outside : Apart d J V K

namespace Seat
variable (S : Seat d J V G A K) (m : MixT d J V L I ℓ) (f : Generic J V G ℓ)
  (v : Ready d J V G ℓ i j)

def self : TemplateT d J V G L j := ⟨I,ℓ,i,m,v,f⟩

include S m f v
theorem prior : Projection d J V K L (base G ℓ) (interior V A ++ I.map tmE) :=
  m.project S.place S.old S.before (interior_in _ _) f v.1

theorem outer : External d J V K L := by
  have r := regular S.place.hd S.old f m.order v.1
  exact ⟨fun q hq => (S.old.info (S.before.mem_iff.mpr (List.mem_append_left _ hq))).2.1,
    S.outside,m.free,m.free_reg r,fun _ hy => v.1 _ (m.subset hy),fun _ hy => f.upper _ (m.subset hy)⟩

theorem drive : Driven S.place.frame (self m f v).ref (FHG.perW j) (FHG.perW j) :=
  v.2.driven S.place (S.prior m f v).valid

theorem still : Still V (self m f v).ref := (S.outer m f v).still S.place (S.prior m f v)

theorem seen : (self m f v).Seen (base G ℓ) i (restricted d J V L (interior V A) I) :=
  ⟨v.2,(S.prior m f v).valid,fun _ _ _ => rfl,
    fun _ hx => (S.prior m f v).middle S.place (S.outer m f v) hx,
    fun _ hx => (S.prior m f v).off hx⟩

theorem fits : (self m f v).Fits (interior V A) I := by
  have s := S.seen m f v
  refine ⟨((m.legal_iff S.place.pos).mp v.1).2,?_⟩
  let z := self m f v
  let Y : Word := fun x => if x ∈ V.sites then z.stop x else z.start x
  refine ⟨Y,(run_ch _ _ _).mpr (fun x => ?_),fun _ hx => if_pos hx⟩
  by_cases hx : x ∈ V.sites
  · rw [s.middle x hx,show Y x = z.stop x from if_pos hx]
    exact (S.drive m f v).mid (chron_so _) (S.still m f v) hx
  rw [s.off x hx,show Y x = z.start x from if_neg hx]
  rfl

theorem inner_word {x : Site} {t : ℝ} (hx : x ∈ V.sites) (ht : V.t0 < t ∧ t < V.t1) :
    wordAt (FHG.perW i) (FHG.liftH d J (FHG.perW i) (base G ℓ)).acts t x =
      wordAt (self m f v).start (restricted d J V L (interior V A) I) t x := by
  have s := S.seen m f v
  refine (s.indexed.lifted S.place s.regular hx ⟨ht.1.le,ht.2.le⟩).trans ?_
  exact (piece_word (chron_so _) (chron_so _) (s.indexed.forward S.place s.regular) (ends V)
    (u:=(self m f v).start) (fun x _ => rfl) s.middle s.off hx ht.1.le ht.2).symm

theorem valid : Valid V (self m f v).bare (FH.T.tG A) I :=
  (self m f v).before_iff.mpr (S.fits m f v)

theorem word {x : Site} {t : ℝ} (hx : x ∈ V.sites) (ht : V.t0 < t ∧ t < V.t1) :
    wordAt (FHG.perW i) (FHG.liftH d J (FHG.perW i) (base G ℓ)).acts t x =
      wordAt (self m f v).start (events (self m f v).bare V (FH.T.tG A) I) t x := by
  rw [(self m f v).bare_events]
  exact S.inner_word m f v hx ht

theorem halves (q : Nest V R) : (halvesT d J R ℓ).Perm (hv R I) :=
  m.nested S.place (S.outer m f v) q

end Seat

#print axioms Seat.valid
#print axioms Seat.word
#print axioms Seat.halves
end P84B
