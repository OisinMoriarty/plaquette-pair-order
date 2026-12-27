/-
Endpoint cancellation for an arbitrary layer division. At each site, each beginning has a distinct corresponding end, counting the outer faces in reverse.
-/
import FH.C8_Layout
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
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {ι G : Type} [AddCommGroup G] {I : Finset ι} {B : ι → Box} {S : Set ℝ}
  {lev : ι → ℕ} {x : Site} {lam : Record} {W₀ : ℝ → Word}


theorem times_eq {J : Type} [Fintype J] {l r : J → ℝ} (hi : Function.Injective l)
    (hc : ∀ i, ∃ j, r j = l i) (F : ℝ → G) : (∑ i, F (l i)) = ∑ i, F (r i) := by
  choose p hp using hc
  have hip : Function.Injective p := fun a b e => hi (by rw [← hp a,← hp b,e])
  exact Fintype.sum_bijective p ⟨hip,Finite.surjective_of_injective hip⟩ _ _ fun i => by rw [hp]

theorem duration (W : Box) : W.t0 < W.t1 := lt_add_of_pos_right _ W.hlen

theorem telescope (h : Lay I B Q S lev) (hx : x ∈ Q.sites) (F : ℝ → G) :
    F Q.t1 + (∑ i ∈ I with x ∈ (B i).sites, F (B i).t0) =
    F Q.t0 + (∑ i ∈ I with x ∈ (B i).sites, F (B i).t1) := by
  let J := I.filter fun i => x ∈ (B i).sites
  let l : Option J → ℝ := fun o => o.elim Q.t1 fun i => (B i).t0
  let r : Option J → ℝ := fun o => o.elim Q.t0 fun i => (B i).t1
  have mem (i : J) := mem_filter.mp i.property
  have a (i : J) := (duration (B i)).trans_le (h.D.sub _ (mem i).1).2.2
  have g : Function.Injective l := by
    rintro (_|i) (_|j) e
    · rfl
    · exact ((a j).ne' e).elim
    · exact ((a i).ne e).elim
    · change (B i).t0 = (B j).t0 at e
      have hh := lt_min (duration (B i)) (e ▸ duration (B j) : (B i).t0 < (B j).t1)
      obtain ⟨t,ht,hu⟩ := exists_between hh
      refine congrArg some (Subtype.ext (h.D.dis _ (mem i).1 _ (mem j).1 x t (mem i).2
        ⟨ht,(lt_min_iff.mp hu).1⟩ (mem j).2 ⟨by rw [← e];exact ht,(lt_min_iff.mp hu).2⟩))
  have hh : ∀ i, ∃ j, r j = l i := by
    rintro (_|i)
    · obtain ⟨j,hj,m,e⟩ := h.last x hx
      exact ⟨some ⟨j,mem_filter.mpr ⟨hj,m⟩⟩,e⟩
    · rcases h.prev _ (mem i).1 with he|hc
      · exact ⟨none,he.symm⟩
      · obtain ⟨j,hj,m,e,_⟩ := hc.2 x (mem i).2
        exact ⟨some ⟨j,mem_filter.mpr ⟨hj,m⟩⟩,e⟩
  have H := times_eq g hh F
  rw [Fintype.sum_option,Fintype.sum_option] at H
  rw [sum_subtype J (p:=fun i => i ∈ J) (fun _ => Iff.rfl),
    sum_subtype J (p:=fun i => i ∈ J) (fun _ => Iff.rfl)]
  exact H
end FH.C8
#print axioms FH.C8.telescope
