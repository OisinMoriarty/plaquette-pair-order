/-
Active bonds of a word relative to a fixed alternating word. Each move changes the disagreement set at no more than two sites.
-/
import FH.DT_Trajectory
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

namespace Probe
open Classical FH.F4 FH.BR
variable {X ι : Type} [Fintype X] [DecidableEq X]
variable {v : X → ℝ} {I : Finset ι} {k : ι → ℝ} {m : ι → X → Option X}
variable {r s t T : ℝ}

variable {R : Finset Site} {a b : ℝ} {P : Params} {Q : Box} {W : Word} {σ ρ : XR R} {x y : Site}
variable {E : Finset Site} {d : Bool} {A B C D : Letter} {u : Timed}

def scar (E : Finset Site) (W : Word) {R : Finset Site} (σ : XR R) : Finset Site :=
  R.filter fun x => x ∈ E ∨ exw R σ x ≠ W x

theorem scar_stay {us : List Unit1} (h : stR R us σ = some ρ) (hE : ∀ u ∈ us, u.x ∈ E)
    (W : Word) : scar E W σ = scar E W ρ := by
  ext x
  simp only [scar,Finset.mem_filter]
  by_cases hx : x ∈ R
  · by_cases he : x ∈ E
    · simp [he]
    · rw [same h hx (fun u hu e => he (e ▸ hE u hu))]
  · simp [hx]

theorem scar_jump (h : stR R (.move x d A B C D : FreeEvent).units σ = some ρ)
    (E : Finset Site) (W : Word) :
    ((scar E W ρ).card:ℝ) ≤ (scar E W σ).card + 2 := by
  have s : scar E W ρ ⊆ insert x (insert (nbr x d) (scar E W σ)) := by
    intro y hy
    simp only [Finset.mem_insert]
    by_cases a : y = x
    · exact Or.inl a
    by_cases b : y = nbr x d
    · exact Or.inr (Or.inl b)
    refine Or.inr (Or.inr ?_)
    have p := same h (Finset.mem_filter.1 hy).1 (by simp [FreeEvent.units,Ne.symm a,Ne.symm b])
    simp only [scar,Finset.mem_filter,p] at hy ⊢
    exact hy
  exact_mod_cast (show (scar E W ρ).card ≤ (scar E W σ).card + 2 from by
    have ha := Finset.card_le_card s
    have hb := Finset.card_insert_le x (insert (nbr x d) (scar E W σ))
    have hc := Finset.card_insert_le (nbr x d) (scar E W σ)
    omega)

theorem starts (h : stR R (.move x d A B C D : FreeEvent).units σ = some ρ) :
    exw R σ x = A ∧ exw R σ (nbr x d) = B := by
  have n : nbr x d ≠ x := by cases d <;> simp [nbr,Prod.ext_iff]
  simp only [stR,FreeEvent.units,runUnits,Unit1.app] at h
  split_ifs at h <;> simp_all

theorem scar_bond (hw : Squares.frozen R W)
    (ok : (.move x d A B C D : FreeEvent).ok R)
    (h : stR R (.move x d A B C D : FreeEvent).units σ = some ρ) (E : Finset Site) :
    x ∈ scar E W σ ∨ nbr x d ∈ scar E W σ := by
  obtain ⟨hx,hn,mv⟩ := ok
  by_contra p
  simp only [scar,Finset.mem_filter,hx,hn,true_and,not_or,not_not] at p
  obtain ⟨p1,p2⟩ := starts h
  have adj : adjacent x (nbr x d) := by cases d <;> simp [adjacent,nbr]
  have u := Squares.blocked hw hx hn adj C D
  rw [← p.1.2,← p.2.2,p1,p2,mv] at u
  contradiction

theorem scar_contacts (T : Finset Site) (d : Bool) :
    (R.filter (fun x => x ∈ T ∨ nbr x d ∈ T)).card ≤ T.card + T.card := by
  let U := R.filter fun x => nbr x d ∈ T
  have a : U.image (fun x => nbr x d) ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hx).2
  have u : U.card ≤ T.card := by
    have b := Finset.card_le_card a
    rw [Finset.card_image_of_injective _ (by
      intro x y
      cases d <;> simp [nbr,Prod.ext_iff])] at b
    exact b
  refine (Finset.card_le_card (t := T ∪ U) ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left u _))
  intro x hx
  obtain ⟨hx,h⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_union.2 (h.imp_right fun k => Finset.mem_filter.2 ⟨hx,k⟩)

end Probe
end FH.DT
#print axioms FH.DT.Probe.scar_bond
#print axioms FH.DT.Probe.scar_contacts

