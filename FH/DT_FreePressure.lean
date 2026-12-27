/-
The zero-field open-parent exponential moment is controlled by the pressure and one surface term per dyadic piece.
-/
import FH.DT_FreeSplit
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


namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}


def expected (z : State) (b : V3_D) (Q : Box) (lam : Record) (H : List Ev → ℝ≥0∞) :=
  J Q.t0 Q.t1 (FH.HX.Sh.up (functional z b Q lam H))

def fee (τ C e : ℝ) := 7 * tariff τ 0 0 + rateC τ C e + 8

theorem combine (P : Params) (dv : Dv I B Q S)
    (a : ∀ i ∈ I, PieceDomain k (B i)) (he : P.ε₀ ≤ 1) (hσ : 0 < P.σ) (ht : P.τ = τ) :
    pieceCost I B P.ε₀ + (∑ i ∈ I, maximum P τ C e (B i)) + (∑ i ∈ I, rimFee P 0 (B i)) ≤
    P.p*Q.vol + fee τ C e * weightCost B I P.σ := by
  have h := cost_sum P 0 0 he (fun i hi => domain_len (a i hi))
  simp only [add_zero,ht] at h
  have t : ∑ i ∈ I, surface (B i) ≤ 7 * weightCost B I P.σ := by
    rw [weightCost,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => domain_surface (a i hi) hσ
  have j := mul_le_mul_of_nonneg_left t (tariff_nn P 0 0)
  rw [ht] at j
  unfold maximum fee weightCost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,dv.vol,← Finset.mul_sum]
  rw [← Finset.mul_sum] at h
  unfold weightCost at j
  linarith only [h,j]

set_option maxHeartbeats 400000 in
theorem bound (p : Parent m Q) (hm : 2 ≤ m)
    (d : Dv I B (FHG.tbox m m) S) (hs : FH.KQ.Sup z Φ) (wall : Unrestricted 16 Q lam)
    (n : blind m τ u l ⊆ S) (g : 0 < gross τ) (f : Counted I B lam u l F)
    (a : ∀ i ∈ I, PieceDomain k (B i)) (hc : Cubic z k 16 q e)
    (c : Local z.P Φ k τ C e) (s : Spaced u) (hσ : 0 < z.P.σ) (ht : z.P.τ = τ) (r : Seen F) :
    expected z 0 Q lam (moment τ F) ≤ er (Real.exp
      (z.P.p*Q.vol + fee τ C e * weightCost B I z.P.σ)) := by
  have b := split p hm d hs wall n (net_pos g).le f
  have dv := p.transfer hm d
  have h := area_integrate (U:=fun i => er (Real.exp (maximum z.P τ C e (B i))))
    d b (seen_moment hs r) (fun _ _ => offers_mm hs.2)
    (fun _ i hi => total_price g hs hc c (a i hi) (surface_legal dv hi wall) s hσ)
  rw [show (FHG.tbox m m).t0 = Q.t0 from p.left.symm,show (FHG.tbox m m).t1 = Q.t1 from (tlen hm).trans p.right.symm] at h
  refine h.trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum,
    er_exp,er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (combine _ dv a hs.2.small hσ ht))

end Free
end FH.DT
#print axioms FH.DT.Free.bound

