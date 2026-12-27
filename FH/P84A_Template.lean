/-
A torus filling template based at the cut. Its common exterior includes the rotated endpoint word.
-/
import FH.P84A_Middle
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

def Ready (d J : ℕ) (V : Box) (B : FHG.Graph) (ℓ : List Ev) (i j : PA.KT d) :=
  legal d ℓ ∧ Indexed d J V (base B ℓ) i j

structure TemplateT (d J : ℕ) (V : Box) (G : FHG.Graph) (L : List Ev) (j : PA.KT d) where
  piece : List Ev
  whole : List Ev
  original : PA.KT d
  mix : MixT d J V L piece whole
  valid : Ready d J V G whole original j
  generic : Generic J V G whole

theorem Place.close (p : Place d J V)
    (z : Driven p.frame (opening d J V T) (perW j) (perW j)) :
    run (opening d J V T) (perW j) = some (perW j) := by
  obtain ⟨y,r,h⟩ := z
  refine (run_iff _ _ _).mpr (fun x => ?_)
  by_cases hx : x ∈ p.frame.sites
  · exact ((run_iff _ _ _).mp r x).trans (congrArg some (h x hx))
  rw [p.opening_out hx]
  rfl

def restricted (d J : ℕ) (V : Box) (L : List Ev) (U : List Timed) (I : List Ev) :=
  chron (innerActs d J V L (U ++ I.map tmE))

namespace TemplateT
variable (z : TemplateT d J V G L j)

def ref := opening d J V (base G z.whole)
def start := wordAt (perW j) z.ref V.t0
def stop := wordAt (perW j) z.ref V.t1
def bare : Record := ⟨z.start,z.stop,halvesT d J V L⟩
def wall (rk : FHG.RankRule) (A : FHG.Graph) : Record :=
  ⟨z.start,z.stop,halvesT d J V L ++ FHG.capsOf rk V A⟩

def Fits (U : List Timed) (I : List Ev) :=
  (∀ y ∈ I, y.2.ok V.sites) ∧ Driven V (restricted d J V L U I) z.start z.stop

structure Seen (T : List Timed) (i : PA.KT d) (N : List Timed) : Prop where
  indexed : Indexed d J V T i j
  regular : Regular d J T
  mirror : Mirror V (opening d J V T) z.ref
  middle : ∀ x ∈ V.sites, alx x N = mid V x (opening d J V T)
  off : ∀ x, x ∉ V.sites → alx x N = []

theorem prior (h : LocalCut d J V rk G A H K) :
    Projection d J V K L (base G z.whole) (interior V A ++ z.piece.map tmE) :=
  h.prior z.mix z.generic z.valid.1

include z in
theorem outer (h : LocalCut d J V rk G A H K) : External d J V K L :=
  h.external z.mix z.generic z.valid.1

theorem drive (h : LocalCut d J V rk G A H K) :
    Driven h.place.frame z.ref (perW j) (perW j) :=
  z.valid.2.driven h.place (z.prior h).valid

theorem still (h : LocalCut d J V rk G A H K) : Still V z.ref :=
  (z.outer h).still h.place (z.prior h)

theorem plain_bare : plain z.bare := fun _ ha => (half_info ha).2

theorem caps (rk : FHG.RankRule) (A : FHG.Graph) :
    (z.wall rk A).caps = FHG.capsOf rk V A := by
  have a : (halvesT d J V L).filter (fun q => q.kind = .cap) = [] :=
    List.filter_eq_nil_iff.mpr fun q h => by simp [z.plain_bare q h]
  have b : (FHG.capsOf rk V A).filter (fun q => q.kind = .cap) = FHG.capsOf rk V A := by
    refine List.filter_eq_self.mpr fun q h => ?_
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    rfl
  rw [Record.caps,wall,List.filter_append,a,b,List.nil_append]

theorem pres (rk : FHG.RankRule) (A : FHG.Graph) (B : FH.Graph) :
    FH.presG V (z.wall rk A) B = FH.presG V z.bare B := by
  have a : (halvesT d J V L).filter (fun q => q.kind ≠ .cap) = halvesT d J V L :=
    List.filter_eq_self.mpr fun q h => by simp [z.plain_bare q h]
  have b : (FHG.capsOf rk V A).filter (fun q => q.kind ≠ .cap) = [] := by
    refine List.filter_eq_nil_iff.mpr fun q h => ?_
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    simp [FHG.capOf]
  rw [FH.presG,wall,List.filter_append,a,b,List.append_nil,no_caps z.plain_bare]
  rfl

theorem bare_events (A : FHG.Graph) (I : List Ev) :
    events z.bare V (FH.T.tG A) I = restricted d J V L (interior V A) I := by
  rw [events,restricted,innerActs,List.append_assoc]
  rfl

theorem wall_events (rk : FHG.RankRule) (A : FHG.Graph) (I : List Ev) :
    events (z.wall rk A) V FH.Graph.empty I = restricted d J V L (capping rk V A) I := by
  have e : nodes V FH.Graph.empty = [] := rfl
  rw [events,restricted,innerActs,e,List.append_nil,Record.timed,wall,
    List.map_append,List.append_assoc]
  rfl

theorem before_iff :
    Valid V z.bare (FH.T.tG A) I ↔ z.Fits (interior V A) I := by
  unfold Valid Fits
  rw [z.bare_events]
  rfl

theorem after_iff :
    Valid V (z.wall rk A) FH.Graph.empty I ↔ z.Fits (capping rk V A) I := by
  unfold Valid Fits
  rw [z.wall_events]
  rfl

end TemplateT

#print axioms Place.close
#print axioms TemplateT.prior
#print axioms TemplateT.drive
#print axioms TemplateT.still
#print axioms TemplateT.plain_bare
#print axioms TemplateT.caps
#print axioms TemplateT.pres
#print axioms TemplateT.bare_events
#print axioms TemplateT.wall_events
#print axioms TemplateT.before_iff
#print axioms TemplateT.after_iff
end FH.P84A
