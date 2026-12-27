/-
  A discrete translated face bound from rectangular pressures, the first count moment and interior balance, in any of the three directions.
-/
import FH.SH_QTurn
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

theorem Quotes.free (R : Patch) (h : Quotes μ H (S.image (rot o)) R.r α ε C A B σ)
    (hg : FH.GraphOk H.Q H.G) (hf : ∀ fl, μ.live fl → good H fl) (hm : Paid μ (massBound H) M)
    (hc : 0 ≤ c) (hd : R.r ≤ c * (2:ℝ)^R.m)
    (hl : Local μ S (field H o) 0 (2^R.m) R.a R.b) :
    Paid μ (R.total (field H o) S)
      (Patch.freeC σ c * (2*(factor C ε*A) + (2*(factor C ε*B)+16*M)*R.r^(σ-1))) :=
  R.free (h.inputs hg hf hm) hc hd hl

#print axioms Quotes.free
end FH.QG.SH.MF.Tr
