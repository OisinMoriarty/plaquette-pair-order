/-
G.16. One required letter on a bond, paid for by at most five events. No stock condition.
-/
import FH.R7_Std
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

theorem reach_more (h : R ⊆ S) (r : Reach R k p w v) : Reach S k p w v := by
  obtain ⟨l,a,b,c,e⟩ := r
  refine ⟨l,fun f hf => ?_,b,c,e⟩
  have m := a f hf
  cases f with
  | pin => exact ⟨h m.1,m.2⟩
  | move => exact ⟨h m.1,h m.2.1,m.2.2⟩

theorem put_odd (hx : x ∈ R) (hy : y ∈ R) (e : adj x y) (a : w x ≠ .s) :
    ∃ b, Reach R 5 5 w (set2 w x .s y b) := by
  have ne := adj_ne e
  have r := pinTo hx a (a := .e) (by decide)
  by_cases c : w y = .s
  · have r' := mv hx hy e (w := Function.update w x .e) (a := .s) (b := .e)
      (by rw [Function.update_self, Function.update_of_ne ne.symm,c];rfl)
    refine ⟨.e,?_⟩
    simpa only [set2, Function.update_idem] using (r.trans r').mono (show 2+1 ≤ 5 by decide) (show 2+0 ≤ 5 by decide)
  have t := pinTo (w := Function.update w x .e) hy (a := .d)
    (by rw [Function.update_of_ne ne.symm];exact c) (by decide)
  have r' := mv hx hy e (w := set2 w x .e y .d) (a := .s) (b := .s)
    (by rw [set2, Function.update_of_ne ne, Function.update_self, Function.update_self]; rfl)
  refine ⟨.s,?_⟩
  have q := ((r.trans t).trans r').mono (show 2+2+1 ≤ 5 by decide) (show 2+2+0 ≤ 5 by decide)
  rw [set2,set2, Function.update_comm ne.symm, Function.update_idem,
      Function.update_idem] at q
  exact q

theorem put_even (hx : x ∈ R) (hy : y ∈ R) (e : adj x y) (a : w x = .s)
    {l : Letter} (b : l ≠ .s) :
    ∃ out, Reach R 5 5 w (set2 w x l y out) := by
  have ne := adj_ne e
  obtain ⟨i,t⟩ : ∃ i, Reach R 3 3 w (set2 w x .e y i) := by
    by_cases c : w y = .s
    · have q := mv hx hy e (w := w) (a := .e) (b := .d) (by rw [a,c];rfl)
      exact ⟨.d,q.mono (by decide) (by decide)⟩
    have r := pinTo hy c (a := .e) (by decide)
    have r' := mv hx hy e (w := Function.update w y .e) (a := .e) (b := .s)
      (by rw [Function.update_of_ne ne,a,Function.update_self];rfl)
    have q := (r.trans r').mono (show 2+1 ≤ 3 by decide) (show 2+0 ≤ 3 by decide)
    rw [set2, Function.update_comm ne.symm, Function.update_idem] at q
    exact ⟨.s,q⟩
  have f := pinTo (w := set2 w x .e y i) hx
    (by rw [set2, Function.update_of_ne ne, Function.update_self];decide) b
  have q := t.trans f
  rw [set2, Function.update_comm ne.symm, Function.update_idem] at q
  exact ⟨i,q⟩

theorem put (hx : x ∈ R) (hy : y ∈ R) (e : adj x y) (w : Word) (l : Letter) :
    ∃ out, Reach R 5 5 w (set2 w x l y out) := by
  have ne := adj_ne e
  by_cases a : w x = .s
  · by_cases b : l = .s
    · refine ⟨w y,?_⟩
      rw [show set2 w x l y (w y) = w by rw [set2,b,← a,Function.update_eq_self, Function.update_eq_self]]
      exact (Reach.refl _).mono (by decide) (by decide)
    exact put_even hx hy e a b
  by_cases b : l = .s
  · rw [b];exact put_odd hx hy e a
  have t := (pinTo hx a b).mono (show 2 ≤ 5 by decide) (show 2 ≤ 5 by decide)
  refine ⟨w y,?_⟩
  rw [set2, Function.update_comm ne, Function.update_eq_self]
  exact t
#print axioms put
end FH.RS16
