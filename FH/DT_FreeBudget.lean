/-
For each subset of observation times the checkerboard discount pays its exponential bonus in full. The entropy of the subsets is bounded by one additional surface term.
-/
import FH.DT_FreeTerms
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

def bill (P : Params) (τ C e : ℝ) (Q : Box) := P.p*Q.vol + rateC τ C e * Q.s^(2+P.σ)

theorem e_le (g : 0 < gross τ) : e ≤ rateC τ C e := by
  have a : 0 ≤ wide τ C := le_trans (by norm_num) (le_max_left _ _)
  have h := net_pos g
  exact le_add_of_nonneg_right (by positivity)

theorem tick_price (g : 0 < gross τ) (hs : FH.KQ.Sup z Φ) (hc : Cubic z m 16 q e)
    (c : Local z.P Φ m τ C e) (r : PieceDomain m Q) (p : legal Q π)
    (s : Spaced u) (v : T ⊆ ticks Q u l) (k : T = ∅ ∨ good τ Q π u T)
    (x y : XR Q.sites) :
    observed z.P Φ Q π (tests Q u T) x y ≤
      er (Real.exp (bill z.P τ C e Q - bonus τ Q T)) := by
  rcases k with k|k
  · subst T
    simp only [tests, Finset.filter_empty,Finset.image_empty,bonus,Finset.card_empty,
      Nat.cast_zero,mul_zero,sub_zero]
    refine (empty_side hs hc r p x y).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    exact add_le_add_left (mul_le_mul_of_nonneg_right (e_le g)
      (Real.rpow_nonneg (by linarith [domain_len r,domain_dur r]) _)) _
  exact c r k.1 s (fun j hj => (Finset.mem_filter.1 (v hj)).2) k.2 x y

theorem one_price (g : 0 < gross τ) (hs : FH.KQ.Sup z Φ) (hc : Cubic z m 16 q e)
    (c : Local z.P Φ m τ C e) (r : PieceDomain m Q) (p : legal Q π)
    (s : Spaced u) (v : T ⊆ ticks Q u l) :
    J Q.t0 Q.t1 (offer z.P Φ τ Q π u T) ≤
      er (Real.exp (4*Q.sites.card + bill z.P τ C e Q)) := by
  have a : ∀ x, MM (sampled z.P Φ Q π u T x) := fun x => sample_mm hs.2
  have b : MM (fun M => ∑' x, sampled z.P Φ Q π u T x M) :=
    fun n ev => Measurable.ennreal_tsum fun x => a x n ev
  unfold offer
  split
  · rename_i k
    rw [J_mul b,J_tsum a]
    have d : (∑' x, J Q.t0 Q.t1 (sampled z.P Φ Q π u T x)) ≤
        16 ^ Q.sites.card * er (Real.exp (bill z.P τ C e Q - bonus τ Q T)) :=
      (ENNReal.tsum_le_tsum fun x : Wd Q.sites => tick_price g hs hc c r p s v k
        (restrict Q.sites x.1.1) (restrict Q.sites x.1.2)).trans (Wd_sum _ _)
    refine le_trans (mul_le_mul_left' (d.trans (mul_le_mul_right' (pow16 _) _)) _) ?_
    rw [er_exp,er_exp]
    exact le_of_eq (by congr 2; ring)
  simp [J]

theorem tick_count (s : Spaced u) (r : PieceDomain m Q) :
    ((ticks Q u l).card:ℝ) ≤ 2*Q.s^2 := by
  have d := card_window s (x:=Q.t0) (y:=Q.t1) (K:=ticks Q u l)
    (by unfold Box.t1; linarith [Q.hlen]) (fun i hi => (Finset.mem_filter.1 hi).2)
  unfold Box.t1 at d
  nlinarith [domain_len r,domain_dur r]

end Free
end FH.DT
#print axioms FH.DT.Free.one_price

