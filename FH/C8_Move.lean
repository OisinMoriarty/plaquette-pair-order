/-
Both halves of a core crossing are part of the discrete glue datum.
Orient each physical bond in the positive direction and recover its data from that event.
-/
import FH.C8_Fixed
import FH.R7_Word
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
variable {Q Qc : Box} {d : CoreDatum} {ts : Fin d.n → ℝ} {u w : Unit1} {f : Face} {t : ℝ}

def elm (t : ℝ) (u : Unit1) (f : Face) : Action := ⟨t,u,f,faceFoot f u.x t,.half⟩

def hop (u w : Unit1) (f : Face) : FreeEvent := match f with
  | .x1lo => .move w.x true w.a u.a w.a' u.a'
  | .x2lo => .move w.x false w.a u.a w.a' u.a'
  | .x1hi => .move u.x true u.a w.a u.a' w.a'
  | _ => .move u.x false u.a w.a u.a' w.a'

def readHop (Qc : Box) (ev : FreeEvent) : Option (Unit1 × Unit1 × Face) := match ev with
  | .move x h a b a' b' =>
    if x ∈ Qc.sites then some (⟨x,a,a'⟩, ⟨nbr x h,b,b'⟩, if h then .x1hi else .x2hi)
    else some (⟨nbr x h,b,b'⟩, ⟨x,a,a'⟩, if h then .x1lo else .x2lo)
  | _ => none

structure Crossing (Qc : Box) (u w : Unit1) (f : Face) : Prop where
  inn : u.x ∈ Qc.sites
  out : w.x ∉ Qc.sites
  pos : match f with
    | .x1lo => nbr w.x true = u.x
    | .x2lo => nbr w.x false = u.x
    | .x1hi => nbr u.x true = w.x
    | .x2hi => nbr u.x false = w.x
    | _ => False
  mov : ordMove u.a w.a u.a' w.a' = true

theorem at_cross (hd : CoreDatum.Ok Qc d) (i : Fin d.n) :
    Crossing Qc (d.inn i) (d.out i) (d.f i) := by
  obtain ⟨hf, hx, hy, ha, hu, hw, hm⟩ := hd.2 i
  refine ⟨hx, hy, ?_, hm⟩
  unfold adjacent at ha
  generalize d.f i = f at *
  cases f <;> simp only [faceDepth, Face.temporal, Bool.true_eq_false] at hf hu hw ⊢
  all_goals
    simp only [nbr, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq, Prod.ext_iff]
    first
    | have e : (d.inn i).x.1 = (d.out i).x.1 + 1 := by exact_mod_cast (show ((d.inn i).x.1 : ℝ) = (d.out i).x.1 + 1 by linarith)
    | have e : (d.out i).x.1 = (d.inn i).x.1 + 1 := by exact_mod_cast (show ((d.out i).x.1 : ℝ) = (d.inn i).x.1 + 1 by linarith)
    | have e : (d.inn i).x.2 = (d.out i).x.2 + 1 := by exact_mod_cast (show ((d.inn i).x.2 : ℝ) = (d.out i).x.2 + 1 by linarith)
    | have e : (d.out i).x.2 = (d.inn i).x.2 + 1 := by exact_mod_cast (show ((d.out i).x.2 : ℝ) = (d.inn i).x.2 + 1 by linarith)
    constructor <;> omega

namespace Crossing

theorem decode (h : Crossing Qc u w f) : readHop Qc (hop u w f) = some (u,w,f) := by
  have k := h.pos
  cases f <;> simp only at k <;> first | contradiction | simp [readHop, hop, h.inn, h.out, k]

theorem half (h : Crossing Qc u w f) (ht : Qc.t0 < t ∧ t < Qc.t1) :
    hv1 Qc (t,hop u w f) = [elm t u f] := by
  have k := h.pos
  cases f <;> simp only at k <;> first | contradiction | simp [hv1, hop, h.inn, h.out, k, ht, elm]

theorem other (h : Crossing Qc u w f) (hu : u.x ∉ Q.sites) (hw : w.x ∈ Q.sites)
    (ht : Q.t0 < t ∧ t < Q.t1) : hv1 Q (t,hop u w f) = [elm t w f.opp] := by
  have k := h.pos
  cases f <;> simp only at k <;> first | contradiction | simp [hv1, hop, hu, hw, k, ht, elm,Face.opp]

theorem legal (h : Crossing Qc u w f) (hu : u.x ∈ Q.sites) (hw : w.x ∈ Q.sites) :
    (hop u w f).ok Q.sites ∧ (hop u w f).isPin = false := by
  have k := h.pos
  have rev : ordMove w.a u.a w.a' u.a' = true := (R7.ord_symm ..).trans h.mov
  cases f <;> simp only at k <;> first | contradiction | simp [FreeEvent.ok, FreeEvent.isPin, hop, hu, hw, k, h.mov, rev]
end Crossing

def moves (d : CoreDatum) (i : Fin d.n) := hop (d.inn i) (d.out i) (d.f i)

theorem times (h : WellFormed Qc (d.rcd ts)) (i : Fin d.n) : Qc.t0 < ts i ∧ ts i < Qc.t1 := by
  have a : elm (ts i) (d.inn i) (d.f i) ∈ (d.rcd ts).acts := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact ⟨(h _ a).2.1,(h _ a).2.2.1⟩

theorem kc (hd : CoreDatum.Ok Qc d) (h : WellFormed Qc (d.rcd ts)) (i : Fin d.n) :
    Kc Qc (ts i) (moves d i) := by
  rw [Kc,moves,(at_cross hd i).half (times h i)]
  simp
end FH.C8
#print axioms FH.C8.kc
