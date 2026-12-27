/-
Summing the local alternatives and comparison of the resulting local majorant with the actual interior path.
-/
import FH.DT_FreeBudget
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

def maximum (P : Params) (τ C e : ℝ) (Q : Box) :=
  4 * Q.sites.card + P.p*Q.vol + (rateC τ C e+8)*Q.s^(2+P.σ)

theorem total_price (g : 0 < gross τ) (hs : FH.KQ.Sup z Φ) (hc : Cubic z m 16 q e)
    (c : Local z.P Φ m τ C e) (r : PieceDomain m Q) (p : legal Q π)
    (s : Spaced u) (hσ : 0 < z.P.σ) :
    J Q.t0 Q.t1 (offers z.P Φ τ Q π u l) ≤ er (Real.exp (maximum z.P τ C e Q)) := by
  unfold offers
  rw [Charge.J_sum _ (fun _ => offer_mm hs.2)]
  refine (Finset.sum_le_sum fun T hT =>
    one_price g hs hc c r p s (Finset.mem_powerset.1 hT)).trans ?_
  rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have k : (2:ℝ≥0∞) ^ (ticks Q u l).card ≤ er (Real.exp (4 * (ticks Q u l).card)) :=
    (pow_le_pow_left₀ (zero_le _) (show (2:ℝ≥0∞) ≤ 16 by norm_num) _).trans (pow16 _)
  refine (mul_le_mul_right' k _).trans ?_
  rw [er_exp]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  unfold maximum bill
  linarith only [tick_count (l:=l) s r,FH.R8.rpow_side ((domain_len r).trans_eq (domain_dur r)) hσ]

theorem enter (h : ∀ x, x ∉ Q.sites → w x = .e ∧ v x = .e)
    (p : T ⊆ ticks Q u l) (x : T = ∅ ∨ good τ Q π u T)
    (k : Flags Q.sites (tests Q u T) w (order π ℓ)) (s : Srt ℓ) :
    er (Real.exp (bonus τ Q T)) *
      wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q w v π ℓ ≤ offers P Φ τ Q π u l ℓ := by
  unfold offers
  refine le_trans ?_ (Finset.single_le_sum (f:=fun t => offer P Φ τ Q π u t ℓ)
    (fun _ _ => zero_le _) (Finset.mem_powerset.2 p))
  dsimp only [offer]
  rw [if_pos x]
  refine mul_le_mul_left' ?_ _
  let z : Wd Q.sites := ⟨(w,v),h⟩
  refine le_trans ?_ (ENNReal.le_tsum z)
  unfold sampled
  rw [sample_list s,kept]
  dsimp only [z]
  rw [restore (fun x hx => (h x hx).1),if_pos k,density,
    restore (fun x hx => (h x hx).1),restore (fun x hx => (h x hx).2)]

end Free
end FH.DT
#print axioms FH.DT.Free.total_price
#print axioms FH.DT.Free.enter

