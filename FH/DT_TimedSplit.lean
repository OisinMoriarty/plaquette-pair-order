/-
Chronological concatenation, including the prescribed actions, and exact intermediate words. Only the single cut time is excluded.
-/
import FH.DT_SplitTime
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

def before (t : ℝ) (l : List Timed) := l.filter fun q => decide (q.t < t)
def after (t : ℝ) (l : List Timed) := l.filter fun q => decide (t < q.t)
def early (t : ℝ) (l : List Ev) := l.filter fun q => decide (q.1 < t)
def late (t : ℝ) (l : List Ev) := l.filter fun q => decide (t < q.1)
def order (π : List Timed) (L : List Ev) := chron (π ++ L.map FH.HX.Cu.tmE)

theorem concat (p : ∀ q ∈ l, q.t ≠ t) :
    chron l = chron (before t l) ++ chron (after t l) := by
  have s : So' Timed.t (chron (before t l) ++ chron (after t l)) := by
    refine List.pairwise_append.2 ⟨chron_so _,chron_so _,?_⟩
    intro a ha b hb
    have h : a.t < t := of_decide_eq_true (List.mem_filter.1 ((chron_perm _).mem_iff.1 ha)).2
    have k : t < b.t := of_decide_eq_true (List.mem_filter.1 ((chron_perm _).mem_iff.1 hb)).2
    exact (h.trans k).le
  refine fibg_ext Timed.t (chron_so _) s fun r => ?_
  change fib r (chron l) = fib r (_ ++ _)
  rw [fib_append,fib_chron,fib_chron,fib_chron]
  unfold fib before after
  clear s
  induction l with
  | nil => simp
  | cons q l ih =>
    specialize ih (fun a ha => p a (List.mem_cons_of_mem _ ha))
    rcases lt_or_gt_of_ne (p q List.mem_cons_self) with h|h
    · by_cases e : q.t = r
      · subst r; simp [h,not_lt.2 h.le,ih,-List.filter_filter]
      · simp [h,not_lt.2 h.le,e,ih,-List.filter_filter]
    · by_cases e : q.t = r
      · subst r
        have z : ((l.filter fun a => decide (a.t < t)).filter fun a => decide (a.t = q.t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have u : a.t < t := of_decide_eq_true (List.mem_filter.1 ha).2
          exact fun z => (u.trans h).ne (of_decide_eq_true z)
        simp [h,not_lt.2 h.le,ih,z,-List.filter_filter]
      · simp [h,not_lt.2 h.le,e,ih,-List.filter_filter]

theorem order_cut (u : ∀ q ∈ π, q.t ≠ t) (p : ∀ q ∈ L, q.1 ≠ t) :
    order π L = order (before t π) (early t L) ++ order (after t π) (late t L) := by
  have q : ∀ y ∈ π ++ L.map FH.HX.Cu.tmE, y.t ≠ t := by
    intro y hy
    rcases List.mem_append.1 hy with h|h
    · exact u y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 h
    exact p x hx
  unfold order
  rw [concat q]
  simp only [before,after,List.filter_append,List.filter_map]
  rfl

theorem early_run (h : So' Timed.t l) (p : ∀ q ∈ l', t < q.t) (r : s ≤ t) :
    wordAt w (l ++ l') s = wordAt w l s := by
  have z : (l'.filter fun q => decide (q.t ≤ s)) = [] := List.filter_eq_nil_iff.2
    (fun q hq k => (p q hq).not_ge (le_trans (of_decide_eq_true k) r))
  simp only [wordAt,List.filter_append,z,List.append_nil]

theorem late_run (a : So' Timed.t l) (p' : ∀ q ∈ l', t < q.t) (h : So' Timed.t l') (p : ∀ q ∈ l, q.t < t)
    (r : t ≤ s) (m : run l w = some u) (k : run l' u = some v) :
    wordAt w (l ++ l') s = wordAt u l' s := by
  have z : (l.filter fun q => decide (q.t ≤ s)) = l := List.filter_eq_self.2
    (fun q hq => decide_eq_true ((p q hq).le.trans r))
  have y : So' Timed.t (l'.filter fun q => decide (q.t ≤ s)) := List.Pairwise.filter _ h
  obtain ⟨v',hv'⟩ := FH.F4.run_pre (t:=s) h k
  have x : So' Timed.t (l ++ l'.filter fun q => decide (q.t ≤ s)) := by
    exact List.pairwise_append.2 ⟨a,y,fun e he f hf => (p e he).le.trans
      (p' f (List.mem_filter.1 hf).1).le⟩
  simp only [wordAt,List.filter_append,z,chron_id x,chron_id y,FH.Fin.run_append,m,
    Option.bind_some,hv',Option.getD_some]

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.order_cut
#print axioms FH.DT.Temporal.late_run

