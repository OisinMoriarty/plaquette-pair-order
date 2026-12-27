/- Translated lattice estimate with arbitrary prescribed and free sources and a possibly marked witness law. -/
import FH.P12_Charge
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

theorem Patch.upper_edge (R : Patch) (h : Data μ S F R.r δ A V σ)
    (hp : Variation μ P M) (hB : 1 ≤ B) :
    Bill μ S (R.test F) (R.edge F P (R.stop F B))
      (R.r^2/8) (R.r^2*(36*seriesC σ*rate A V σ R.r + 3*(B*M)*(R.m+1))) := by
  have ha := h.nnA
  have hv := h.nnB
  refine (R.edge_bill h.pos (by positivity) (by positivity)
    (R.adaptive F B h hp hB)).bound le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold allCost rate
  linarith only [mul_le_mul_of_nonneg_right (series_le h.pos) ha]

namespace Thin

variable {N E J : ℝ}

theorem translated (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3) (B τ₀ : ℝ)
    (hB : 1 ≤ B) (hc : 0 ≤ C) (hd : R.r ≤ C * (2:ℝ)^R.m)
    (hi : Inputs μ S (field H o) R.r A V σ)
    (h : Honest μ H) (hy : Margin H.Q S o (2^R.m) R.a R.b)
    (hm : Paid μ (massBound H) M) (hn : Paid μ (fun fl => ((H.hist fl).M:ℝ)) N)
    (ha : Paid μ (fun fl => ∑ p ∈ S, award R hb H o B τ₀ fl p) J) :
    Paid μ (R.total (field H o) S)
      (2*Patch.freeC σ C*Patch.rate A V σ R.r + 12*(B*N)*(R.m+1) +
        4*((2*seriesC σ*M)*R.r^(σ-1)+((S.card:ℝ)*τ₀^2 + J))) := by
  have δ := hi.data hc
  have he := R.upper_edge δ (h.sources_paid o hn) hB
  have hb' := R.remainder δ hi.upper hd (fraction_good hc).2.2 (R.stop (field H o) B)
  have hm' := at_depth h hm R o hi.pos
    (S:=S) (d:=R.stop (field H o) B) (fun fl _ p _ => R.stop_le _ _ fl p)
  refine (trace R hb H o B τ₀ hB (h.local_eq hy) he hb' hm' ha).cost ?_
  unfold Patch.freeC Patch.rate
  exact le_of_eq (by ring)

end Thin
#print axioms Thin.translated
end FH.QG.SH.MF.Tr
