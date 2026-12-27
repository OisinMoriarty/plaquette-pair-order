/-
At most 1026 sample indices are lost by leaving room at the two time faces, regardless of the duration or the phase of the time grid.
-/
import FH.DT_ProbeSeries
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


namespace Inspect
open Classical FH.F4 FH.BR Transfer Temporal Mirror
variable {m : ℕ} {Q B : Box} {P : Params} {Φ : FHG.MPot} {z : State}
variable {τ cμ cp C d e ε α t s x y : ℝ} {j : ℤ} {π : List Timed} {A B₁ : Finset ℝ}
variable {u : ℕ → ℝ} {K : Finset ℕ} {i j' : ℕ}


def tests (Q : Box) (u : ℕ → ℝ) (K : Finset ℕ) : Finset ℝ :=
  (K.filter (fun i => Room Q (u i))).image u

theorem card_window (h : Spaced u) (b : x ≤ y) (k : ∀ i ∈ K, x ≤ u i ∧ u i ≤ y) :
    (K.card:ℝ) ≤ y-x+1 := by
  rcases K.eq_empty_or_nonempty with r|r
  · subst K; simp; linarith
  let i := K.min' r
  let j := K.max' r
  have a : i ∈ K := Finset.min'_mem _ _
  have d : j ∈ K := Finset.max'_mem _ _
  have m : i ≤ j := Finset.min'_le _ _ d
  have z : K ⊆ Finset.Icc i j := fun l hl =>
    Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hl,Finset.le_max' _ _ hl⟩
  have v := Finset.card_le_card z
  rw [Nat.card_Icc] at v
  have v' : K.card+i ≤ j+1 := by omega
  have w : (K.card:ℝ)+i ≤ j+1 := by exact_mod_cast v'
  linarith [h i j m,k i a,k j d]

theorem room_loss (h : Spaced u) (k : ∀ i ∈ K, Q.t0 ≤ u i ∧ u i ≤ Q.t1) :
    (K.card:ℝ) ≤ ((K.filter (fun i => Room Q (u i))).card:ℝ)+1026 := by
  let A := K.filter (fun i => u i ≤ Q.t0+512)
  let B := K.filter (fun i => Q.t1-512 ≤ u i)
  have c : K ⊆ K.filter (fun i => Room Q (u i)) ∪ A ∪ B := by
    intro i hi
    by_cases a : u i ≤ Q.t0+512
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi,a⟩))
    by_cases b : Q.t1-512 ≤ u i
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi,b⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi,
      lt_of_not_ge a,by linarith⟩))
  have v := (Finset.card_le_card c).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have aa := card_window h (x:=Q.t0) (y:=Q.t0+512) (K:=A) (by linarith)
    (fun i hi => ⟨(k _ (Finset.mem_filter.1 hi).1).1,(Finset.mem_filter.1 hi).2⟩)
  have bb := card_window h (x:=Q.t1-512) (y:=Q.t1) (K:=B) (by linarith)
    (fun i hi => ⟨(Finset.mem_filter.1 hi).2,(k _ (Finset.mem_filter.1 hi).1).2⟩)
  have w := Nat.cast_le (α:=ℝ) |>.2 v
  push_cast at w
  linarith

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.room_loss

