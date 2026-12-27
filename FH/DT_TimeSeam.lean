/-
At every contributing list there is exactly one word at the temporal seam, recovered from the initial word and the list. Conversely, any contributing pair with a common word pastes.
-/
import FH.DT_TimeWord
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}
variable {R : Finset Site} {x y z : XR Q.sites}

theorem InRegion.lo (h : InRegion R π) (s : ℝ) : InRegion R (before s π) :=
  fun q hq => h q (List.mem_filter.1 hq).1

theorem InRegion.hi (h : InRegion R π) (s : ℝ) : InRegion R (after s π) :=
  fun q hq => h q (List.mem_filter.1 hq).1

theorem Valid.lo (h : Valid R L) (s : ℝ) : Valid R (early s L) :=
  fun q hq => h q (List.mem_filter.1 hq).1

theorem Valid.hi (h : Valid R L) (s : ℝ) : Valid R (late s L) :=
  fun q hq => h q (List.mem_filter.1 hq).1

def lo (π : List Timed) (L : List Ev) (s : ℝ) := order (before s π) (early s L)
def hi (π : List Timed) (L : List Ev) (s : ℝ) := order (after s π) (late s L)

theorem lt_time (π : List Timed) (L : List Ev) (s : ℝ) : ∀ q ∈ lo π L s, q.t < s := by
  intro q hq
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 hq) with h|h
  · exact of_decide_eq_true (List.mem_filter.1 h).2
  obtain ⟨e,he,rfl⟩ := List.mem_map.1 h
  exact of_decide_eq_true (List.mem_filter.1 he).2

theorem gt_time (π : List Timed) (L : List Ev) (s : ℝ) : ∀ q ∈ hi π L s, s < q.t := by
  intro q hq
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 hq) with h|h
  · exact of_decide_eq_true (List.mem_filter.1 h).2
  obtain ⟨e,he,rfl⟩ := List.mem_map.1 h
  exact of_decide_eq_true (List.mem_filter.1 he).2

def seam (R : Finset Site) (π : List Timed) (L : List Ev) (s : ℝ) (x : XR R) :=
  rsw R (wordAt (exw R x) (order π L) s)

structure Exact (R : Finset Site) (π : List Timed) (L : List Ev) (s : ℝ) (x z y : XR R) : Prop where
  pres : ∀ q ∈ π, q.t ≠ s
  avoid : ∀ q ∈ L, q.1 ≠ s
  good : Valid R L
  path : Path s (lo π L s) (hi π L s) (exw R x) (exw R z) (exw R y)

theorem Exact.id {x y z : XR R} (p : Exact R π L s x z y) : seam R π L s x = z := by
  unfold seam
  rw [order_cut p.pres p.avoid]
  exact congrArg (rsw R) p.path.word |>.trans (rs_ex _)

theorem exact_at (hp : InRegion Q.sites π) (pu : ∀ q ∈ π, q.t ≠ s)
    (pl : ∀ q ∈ L, q.1 ≠ s) (h : density P Φ Q π L x y ≠ 0) :
    Exact Q.sites π L s x (seam Q.sites π L s x) y := by
  obtain ⟨g,r⟩ := hits hp h
  rw [order_cut pu pl,FH.Fin.run_append] at r
  change (run (lo π L s) (exw Q.sites x)).bind (run (hi π L s)) = _ at r
  cases e : run (lo π L s) (exw Q.sites x) with
  | none => simp [e] at r
  | some w =>
    rw [e] at r
    have u := canonical (ordered_on (hp.lo s) (g.lo s)) e
    have k : Exact Q.sites π L s x (rsw Q.sites w) y := by
      refine ⟨pu,pl,g,?_⟩
      rw [u]
      exact ⟨chron_so _,chron_so _,lt_time π L s,gt_time π L s,e,r⟩
    rw [k.id]
    exact k

def pair (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) (L : List Ev)
    (hs : Interior Q s) (x z y : XR Q.sites) : ℝ≥0∞ :=
  density P Φ (first Q hs) (before s π) (early s L) x z *
  density P Φ (last Q hs) (after s π) (late s L) z y

theorem exact_pair {hs : Interior Q s} (hp : InRegion Q.sites π)
    (pu : ∀ q ∈ π, q.t ≠ s) (pl : ∀ q ∈ L, q.1 ≠ s)
    (h : pair P Φ Q π L hs x z y ≠ 0) : Exact Q.sites π L s x z y := by
  obtain ⟨g,r⟩ := hits (Q:=first Q hs) (hp.lo s) (left_ne_zero_of_mul h)
  obtain ⟨g',r'⟩ := hits (Q:=last Q hs) (hp.hi s) (right_ne_zero_of_mul h)
  refine ⟨pu,pl,?_,chron_so _,chron_so _,lt_time π L s,gt_time π L s,r,r'⟩
  intro q hq
  rcases lt_or_gt_of_ne (pl q hq) with u|u
  · exact g q (List.mem_filter.2 ⟨hq,decide_eq_true u⟩)
  · exact g' q (List.mem_filter.2 ⟨hq,decide_eq_true u⟩)

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.exact_at
#print axioms FH.DT.Temporal.exact_pair

