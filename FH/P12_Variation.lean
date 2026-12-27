/- Pin estimates on the true witness law for every translated mask, including the no-pin alternative. -/
import FH.P12_Sources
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

theorem Variation.turns (hv : Variation μ f M) (o : Fin 3) : Variation μ (turn o f) M := by
  intro S
  simpa only [turn,Finset.sum_image (rot_inj o).injOn] using hv (S.image (rot o))

theorem Honest.sources_paid (h : Honest μ H) (o : Fin 3)
    (hs : Paid μ (fun fl => ((H.hist fl).M:ℝ)) M) :
    Variation μ (turn o (sources H)) M := by
  refine Variation.turns (fun S => hs.shrink (fun fl hf => ?_)) o
  exact Thin.total_tv h.graph (h.moves fl hf) S

theorem Honest.sources_zero (h : Honest μ H)
    (hi : ∀ fl, μ.live fl → (H.hist fl).M = 0) (o : Fin 3)
    (hm : Margin H.Q S o n a b) : Local μ S (field H o) 0 n a b := by
  intro fl hl p hp i h₀ j h₁ k h₂
  rw [h.local_eq hm fl hl p hp i h₀ j h₁ k h₂]
  let q := rot o (p+at3 i j k)
  change sources H fl q = 0
  have ht := Thin.total_tv h.graph (h.moves fl hl) {q}
  simpa [hi fl hl] using ht

#print axioms Honest.sources_paid
#print axioms Honest.sources_zero
end FH.QG.SH.MF.Tr
