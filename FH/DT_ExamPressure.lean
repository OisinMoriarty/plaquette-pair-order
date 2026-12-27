/-
An observed torus pressure bound with an explicit uniform discount on the total tested area and no field term.
-/
import FH.DT_ExamSum
import FH.DT_DivField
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


namespace Exam
open Partition Mirror Inspect Temporal FH.F4
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {C e τ D : ℝ} {Ψ : FHG.MPot} {u : ℕ → ℝ} {K : ι → Finset ℕ} {i : ι} {l : ℕ}
variable {π : List Timed} {T : Finset ℕ} {R : Finset Site}


def credit (I : Finset ι) (B : ι → Box) (K : ι → Finset ℕ) :=
  ∑ i ∈ I, (B i).s^2 * (K i).card

def overhead (τ C e D : ℝ) := 7 * tariff τ 0 D + rateC τ C e

theorem combine_cost (P : Params) (hm : 2 ≤ m) (dv : Dv I B (FHG.tbox m m) S)
    (r : Schedule m l τ S I B u K X) (ht : P.τ = τ) (hσ : 0 < P.σ) :
    104*(m:ℝ)^2 + tariff P.τ 0 D * (∑ i ∈ I, surface (B i)) +
        (∑ i ∈ I, Inspect.charge P τ C e (B i) (K i)) ≤
    P.p*(m:ℝ)^3 + 104*(m:ℝ)^2 + overhead τ C e D * weightCost B I P.σ -
        net τ * credit I B K := by
  have t : ∑ i ∈ I, surface (B i) ≤ 7 * weightCost B I P.σ := by
    rw [weightCost,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => domain_surface (r.dom i hi) hσ
  have j := mul_le_mul_of_nonneg_left t (tariff_nn P 0 D)
  rw [ht] at j
  unfold Inspect.charge overhead credit weightCost
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,dv.vol,box_volume hm,
    ← Finset.mul_sum,← Finset.mul_sum,ht]
  unfold weightCost at j
  linarith only [j]

theorem pressure (hd : b₀ ∣ m) (hm : 2 ≤ m) (dv : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m (Φp z m) D) (r : Schedule m l τ S I B u K X)
    (mx : HM X) (c : Local z.P Ψ m τ C e) (ht : z.P.τ = τ) (hσ : 0 < z.P.σ) :
    ZperF z.P (tor Φp z) m 0 X ≤ er (Real.exp
      (z.P.p*(m:ℝ)^3 + 104*(m:ℝ)^2 + overhead τ C e D * weightCost B I z.P.σ -
        net τ * credit I B K)) :=
  (total hd hm dv hu pf r mx c).trans ((amount z.P hm hu.2.small
    (fun i hi => domain_len (r.dom _ hi))).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (combine_cost z.P hm dv r ht hσ))))

theorem supplied {q cμ cp : ℝ} (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (dv : Dv I B (FHG.tbox m m) S) (r : Schedule m l τ S I B u K X) (mx : HM X)
    (s : Supply z m (Φp z m) str D q e) (ok : POk z.P τ cμ cp)
    (ch : Chron z.Φ) (b : Transfer.Bare z.P z.Φ C) (hC : 0 ≤ C) (h : 0 ≤ str)
    (he : 0 ≤ e) (hσ : 0 < z.P.σ) (hε : z.P.ε₀ ≤ tiny τ cμ cp C) :
    ZperF z.P (tor Φp z) m 0 X ≤ er (Real.exp
      (z.P.p*(m:ℝ)^3 + 104*(m:ℝ)^2 + overhead τ C e D * weightCost B I z.P.σ -
        net τ * credit I B K)) := by
  obtain ⟨Ψ,hu⟩ := s.ref
  have c : Local z.P Ψ m τ C e := local_estimate ok hu ch b hC h he s.cubic hσ hε
  exact pressure hd hm dv hu s.pf r mx c ok.tau hσ

end Exam
end FH.DT
#print axioms FH.DT.Exam.supplied

