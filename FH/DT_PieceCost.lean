/-
Collect the endpoint, seam, incidence, and rim expenses into one universal cost per unit area. No regular grid is assumed.
-/
import FH.DT_BoxPrefix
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {C cμ : ℝ} {Ψ : FHG.MPot}

def surface (Q : Box) := 1 + FH.B.bArea Q
def tariff (τ β C : ℝ) := 10 + |C| + 528 * (τ/2 * Real.exp β)

theorem surface_nn (Q : Box) : 0 ≤ surface Q := by
  have := Q.hlen
  unfold surface FH.B.bArea
  positivity

theorem tariff_nn (P : Params) (β C : ℝ) : 0 ≤ tariff P.τ β C := by
  have := P.hτ
  unfold tariff
  positivity

theorem rim_le (P : Params) (β : ℝ) (Q : Box) :
    rimFee P β Q ≤ 528 * (P.τ / 2 * Real.exp β) * FH.B.bArea Q := by
  have a := evs_card (ring Q)
  have b := ring_card Q
  have u : ((evs (ring Q)).card : ℝ) ≤ 528 * (2 * (Q.L1 + (Q.L2:ℝ))) := by
    exact_mod_cast a.trans (Nat.mul_le_mul_left _ b)
  have q := Q.hlen
  have p := P.hτ
  unfold rimFee rateA Box.t1 FH.B.bArea
  rw [add_sub_cancel_left]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
    (show 0 ≤ P.τ / 2 * Real.exp β by positivity)) q.le) ?_
  have t : 0 ≤ (P.τ/2 * Real.exp β) * (Q.L1 * (Q.L2:ℝ)) := by positivity
  linarith

theorem one_cost (P : Params) (β C : ℝ) (Q : Box) (he : P.ε₀ ≤ 1) (hl : 1 ≤ Q.len) :
    2 * ((bdC Q).card:ℝ) * P.ε₀ + (4 * Q.sites.card + C) + rimFee P β Q ≤
    tariff P.τ β C * surface Q := by
  have p := P.hτ
  have a : 0 ≤ FH.B.bArea Q := by unfold FH.B.bArea; positivity
  have u : (Q.sites.card:ℝ) ≤ FH.B.bArea Q := by
    have h : (Q.sites.card:ℝ) = (Q.L1:ℝ) * Q.L2 := by simp [Box.sites]
    unfold FH.B.bArea
    rw [h]
    have b : 0 ≤ ((Q.L1:ℝ) + Q.L2) * Q.len := by positivity
    linarith [show 0 ≤ (Q.L1:ℝ) * Q.L2 by positivity]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * ((bdC Q).card:ℝ) by positivity)
  have v := bdC_card hl
  have r := rim_le P β Q
  unfold tariff surface
  linarith [le_abs_self C, mul_nonneg (abs_nonneg C) a,
    show 0 ≤ P.τ/2 * Real.exp β by positivity]

theorem cost_sum (P : Params) (β C : ℝ) (he : P.ε₀ ≤ 1) (hl : ∀ i ∈ I, 1 ≤ (B i).len) :
    pieceCost I B P.ε₀ + ∑ i ∈ I, (4 * ((B i).sites.card:ℝ) + C) +
      ∑ i ∈ I, rimFee P β (B i) ≤ tariff P.τ β C * ∑ i ∈ I, surface (B i) := by
  have h := Finset.sum_le_sum (s:=I) (fun i hi => one_cost P β C (B i) he (hl i hi))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at h
  unfold pieceCost
  rw [Nat.cast_sum,← mul_assoc]
  exact h

theorem cap_prod (hm : 2 ≤ m) (D : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m Φ C) {f : ι → ℝ}
    (h : ∀ i ∈ I, openSup z str (B i) (bs i) ≤ (f i : EReal)) :
    (∏ i ∈ I, cap z.P Φ str B bs i) ≤
      er (Real.exp ((∑ i ∈ I, (4 * ((B i).sites.card:ℝ) + C)) + ∑ i ∈ I, f i)) := by
  rw [← Finset.sum_add_distrib,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine Finset.prod_le_prod' fun i hi => ?_
  unfold cap
  refine le_trans (mul_le_mul' (pow16 _) (prefix_cap hm D hu pf hi (h i hi))) ?_
  rw [er_exp,add_assoc]

end Partition
end FH.DT
#print axioms FH.DT.Partition.cost_sum
#print axioms FH.DT.Partition.cap_prod

