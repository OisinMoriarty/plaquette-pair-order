/-
Separate unobserved actions from the clocks visible on one torus support, preserving every site trajectory.
-/
import FH.CY_TShell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

def Pointed (X : Finset Cell) (a : Timed) :=
  ∃ u ∈ a.us, ∃ j : ℤ, (u.x,j) ∈ X

def lag (X : Finset Cell) (g : ℝ) (a : Timed) :=
  { a with t := if Pointed X a then a.t else a.t + g }

structure Space (l : List Timed) (g : ℝ) : Prop where
  pos : 0 < g
  less : ∀ a ∈ l, ∀ b ∈ l, a.t < b.t → a.t + g < b.t

theorem space_exists (l : List Timed) : ∃ g, Space l g := by
  have h : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ i j : Fin l.length,
      (l.get i).t < (l.get j).t → (l.get i).t + g < (l.get j).t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : (l.get i).t < (l.get j).t
    · filter_upwards [(eventually_lt_nhds (sub_pos.mpr e)).filter_mono nhdsWithin_le_nhds]
        with g p _
      linarith
    exact Eventually.of_forall fun _ q => (e q).elim
  obtain ⟨g,p,a⟩ := (h.and eventually_mem_nhdsWithin).exists
  refine ⟨g,a,?_⟩
  intro u hu v hv
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  exact p _ _

theorem Space.away (h : Space l g) (ha : a ∈ l) (hb : b ∈ l) :
    a.t + g ≠ b.t := by
  rcases lt_or_ge a.t b.t with e|e
  · exact (h.less a ha b hb e).ne
  exact (show b.t < a.t + g by linarith [h.pos]).ne'

theorem Space.lt (h : Space l g) (ha : a ∈ l) (hb : b ∈ l) (t : a.t < b.t)
    (X : Finset Cell) : (lag X g a).t < (lag X g b).t := by
  have v := h.less _ ha _ hb t
  simp only [lag]
  split_ifs <;> linarith [h.pos]

theorem lag_run (X : Finset Cell) (g : ℝ) (l : List Timed) (w : Word) :
    run (l.map (lag X g)) w = run l w := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,run]
    exact congrArg (fun f => (runUnits a.us w).bind f) (funext ih)

#print axioms space_exists
end FH.CY
