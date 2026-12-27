/-
Endpoint words and free half-action records for actual THist, MHist, including translated trials.
-/
import FH.P84A_ShiftAll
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
open FH.RiskH.Translate hiding sites
open FHG.Anchor (Inner)
variable {o r : Offset} {y : Ev}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

attribute [local irreducible] FHG.cps
variable {m : ℕ} {u : Fin m → ℝ} {v : Fin m → FreeEvent}

def recordM (V : Box) (l : Record) (A : FHG.Graph)
    (u : Fin m → ℝ) (v : Fin m → FreeEvent) : FHG.MHist := ⟨V,l,A,⟨m,u,v⟩,false⟩

theorem rec_pres {l : Record} (g : plain l) (V : Box) (A : FHG.Graph)
    (u : Fin m → ℝ) (v : Fin m → FreeEvent) :
    allActs (recordM V l A u v).pres u v = events l V (FH.T.tG A) (lst u v) := by
  change allActs (FHG.presG V l A) u v = _
  rw [← FH.T.presG_eq,no_caps g]
  unfold events lst allActs
  rw [List.map_ofFn]
  rfl

theorem rec_word {l : Record} (g : plain l) (V : Box) (A : FHG.Graph)
    (u : Fin m → ℝ) (v : Fin m → FreeEvent) (t : ℝ) :
    (recordM V l A u v).word t = wordAt l.wlo (events l V (FH.T.tG A) (lst u v)) t := by
  change wordAt l.wlo (allActs (recordM V l A u v).pres u v) t = _
  rw [rec_pres g]

def TrialRead (d J : ℕ) (o : Offset) (R : Box) (a : FHG.THist) (b : FHG.MHist) :=
  same R (spaceT d o) (wordAt a.lift.w a.lift.acts R.t0) (b.word (shiftT d J o R).t0) ∧
  same R (spaceT d o) (wordAt a.lift.w a.lift.acts R.t1) (b.word (shiftT d J o R).t1) ∧
  (FHG.halves (shiftT d J o R) b.fl).Perm
    ((FHG.halves R a.liftFl).map (move (spaceT d o) (clockT J o)))

namespace TemplateT
variable (z : TemplateT d J V G L j) (h : LocalCut d J V rk G A H K)

include h in
theorem trial (m : MixT d J V L (lst u v) (lst ts ev))
    (f : Generic J V G (lst ts ev)) (a : Ready d J V G (lst ts ev) i j)
    (w : Inner d J R) (q : Nest V (shiftT d J o R)) :
    TrialRead d J o R (recordT d J G i ts ev) (recordM V z.bare A u v) := by
  have g := (z.forward h m f a).2.shifted_faces h (chron_so _) w q
  unfold TrialRead
  rw [rec_lift,rec_word z.plain_bare,rec_word z.plain_bare,rec_halves]
  refine ⟨g.1,g.2,?_⟩
  change (FHG.halves (shiftT d J o R) ⟨_,u,v⟩).Perm _
  rw [halves_hv]
  exact m.shifted h.place (z.outer h) a.1 f w q

def OutsideRead (a : FHG.THist) (R : Box) :=
  (∀ x ∈ R.sites, wordAt a.lift.w a.lift.acts R.t0 x =
    wordAt z.reference.w z.reference.acts R.t0 x) ∧
  (∀ x ∈ R.sites, wordAt a.lift.w a.lift.acts R.t1 x =
    wordAt z.reference.w z.reference.acts R.t1 x) ∧
  (FHG.halves R a.liftFl).Perm (halvesT d J R L)

theorem Seen.trial_outside {z : TemplateT d J V G L j} (s : z.Seen (base B (lst ts ev)) i N)
    (h : LocalCut d J V rk G A H K) (m : MixT d J V L I (lst ts ev))
    (w : Inner d J R) (q : ReadsOutside d J V R) :
    z.OutsideRead (recordT d J B i ts ev) R := by
  unfold OutsideRead
  rw [rec_lift,rec_halves]
  exact ⟨s.remote_trial h w q ⟨le_rfl,(ends R).le⟩,
    s.remote_trial h w q ⟨(ends R).le,le_rfl⟩,
    m.blind (blind_of_remote h.place fun x hx t a b => q x hx t a.le b.le)⟩

end TemplateT


#print axioms rec_pres
#print axioms rec_word
#print axioms TemplateT.trial
#print axioms TemplateT.Seen.trial_outside
end FH.P84A
