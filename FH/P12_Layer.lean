/- Dominate the source response at all residual phases by a three-cell pile. -/
import FH.P12_PinJump
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Layer

def marks (H : Observer) : Sheet := fun fl p => pins H fl (fun j => |j.atCell p|)

def near (H : Observer) := slide (-Z) (marks H) + marks H + slide Z (marks H)

theorem variation (h : Honest μ H) (hm : Paid μ (fun fl => ((H.hist fl).M:ℝ)) M) :
    Variation μ (marks H) M := by
  intro S
  refine hm.shrink fun fl hl => ?_
  have h₁ (p : Pos) : 0 ≤ marks H fl p := add_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  simp only [abs_of_nonneg (h₁ _)]
  have ht : ∑ p ∈ S, marks H fl p = pins H fl (fun j => ∑ p ∈ S, |j.atCell p|) := by
    simp only [marks,pins,Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm]
  rw [ht]
  refine pins_total H fl h.graph (h.moves _ hl) _ fun j => ?_
  simp only [Jump.atCell,abs_ite,abs_zero,Finset.sum_ite_eq]
  split <;> [exact le_rfl;exact abs_nonneg _]

theorem near_tv (h : Honest μ H) (hm : Paid μ (fun fl => ((H.hist fl).M:ℝ)) M) :
    Variation μ (near H) (3*M) := by
  have t := variation h hm
  rw [show 3*M = M+M+M by ring]
  exact ((t.tr _).add t).add (t.tr _)

theorem pins_add (H : Observer) (fl : FreeList) (f g : Jump → ℝ) :
    pins H fl f + pins H fl g = pins H fl (fun j => f j + g j) := by
  simp only [pins,Finset.sum_add_distrib];ring

theorem bound (H : Observer) (hs : 0 ≤ s) (hu : s < 2) :
    Under (lateSrc H s) (near H) := by
  intro fl p
  have h : Band p.2.2 (delay s p) := pulse_band _ (by unfold moment;linarith)
    (by unfold moment;linarith)
  simp only [lateSrc,pins_eq,near,Pi.add_apply,slide_apply,marks,pins_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h.jump _)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h.jump _)

end Layer
#print axioms Layer.bound
#print axioms Layer.near_tv
end FH.QG.SH.MF.Tr
