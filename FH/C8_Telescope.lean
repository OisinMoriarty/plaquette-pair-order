/-
Charge balance on a division follows by two exact sums. The action sum keeps multiplicities and does not require time ordering.
-/
import FH.C8_Ends
import FH.C8_Scene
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


def flow (e : Letter → G) (W₀ : ℝ → Word) (W : Box) :=
  (∑ x ∈ W.sites, e (W₀ W.t1 x)) - ∑ x ∈ W.sites, e (W₀ W.t0 x)

theorem across_sites (h : Dv I B Q S) (F : ι → Site → G) :
    ∑ i ∈ I, ∑ x ∈ (B i).sites, F i x =
      ∑ x ∈ Q.sites, ∑ i ∈ I with x ∈ (B i).sites, F i x := by
  simp only [sum_filter]
  rw [sum_comm (s:=Q.sites)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.sub _ hi).1]

theorem flow_sum (h : Lay I B Q S lev) (e : Letter → G) (w : ℝ → Word) :
    ∑ i ∈ I, flow e w (B i) = flow e w Q := by
  unfold flow
  rw [sum_sub_distrib,across_sites h.D (fun i x => e (w (B i).t1 x)),
    across_sites h.D (fun i x => e (w (B i).t0 x)),← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hh := telescope h hx fun t => e (w t x)
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using hh.symm)

theorem acts_sum (h : Dv I B Q S) (L : List Action) (g : Action → G)
    (hm : ∀ b ∈ L, inB Q b ∧ b.t ∉ S) :
    ∑ i ∈ I, ((L.filter fun b => inB (B i) b).map g).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨⟨m,hl,hr⟩,ha⟩ := hm _ List.mem_cons_self
    obtain ⟨i,hi,hb⟩ := h.cov _ m _ hl hr ha
    have e (j : ι) :
        (((b::L).filter fun b => inB (B j) b).map g).sum =
          (if inB (B j) b then g b else 0) + ((L.filter fun b => inB (B j) b).map g).sum := by
      by_cases he : inB (B j) b <;> simp [he]
    simp_rw [e]
    rw [sum_add_distrib,ih (fun a h => hm _ (List.mem_cons_of_mem _ h)),List.map_cons,List.sum_cons]
    congr 1
    rw [sum_eq_single_of_mem i hi,if_pos (show inB (B i) b from hb)]
    exact fun j hj he => if_neg fun m =>
      he (h.dis _ hj _ hi _ _ m.1 m.2 hb.1 hb.2)

theorem ix_sum (F : N3 → G) (n : ℕ) :
    ∑ i : Index n, F (ix _ i) = ∑ u ∈ skin n, F u := by
  refine sum_bij (fun i _ => ix _ i) (fun i _ => ix_mem _ i)
    (fun i _ j _ e => ix_inj _ e) ?_ (fun _ _ => rfl)
  intro u hu
  obtain ⟨i,rfl⟩ := ix_onto hu
  exact ⟨i,mem_univ _,rfl⟩

end FH.C8
#print axioms FH.C8.flow_sum
#print axioms FH.C8.acts_sum
