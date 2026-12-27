/-
FH.Ts17_Temporal. Control the temporal count deviation as well as the flux. Keep absence of mobility as a separate, explicitly priced event.
-/
import FH.Ts17_Candidate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}

def frozen (R : Box) (lam : Record) (T : Tile) :=
  T.f.temporal = true ∧ ¬ Mobile (T.sites R) (if T.f = .tlo then lam.wlo else lam.whi)

def due (P : Params) (R : Box) (lam rec : Record) (m : ℕ) (T : Tile) :=
  fee P R lam T + 2 * KP R rec T + bill P R lam rec m T

theorem due_nn (p : 0 < P.h₀) (R : Box) (lam rec : Record) (m : ℕ) (T : Tile) :
    0 ≤ due P R lam rec m T := add_nonneg (add_nonneg (fee_nn p ..)
      (by positivity)) (bill_nn p ..)

theorem Data.density (s : Data P R lam rec D) (ht : T.f.temporal = true) :
    let w := if T.f = .tlo then lam.wlo else lam.whi
    |(NP R w T:ℝ) - P.ν * (T.sites R).card| ≤
    |flux P R lam T| + 2 * KP R rec T := by
  rw [← s.time T ht]
  have g : |(sumDn (onTile R lam T):ℝ)| ≤ 2 * KP R lam T := length_dn _
  refine le_trans ?_ (add_le_add (le_refl _) g)
  have a (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa using abs_add_le (x-y) y
  have b (x y : ℝ) : |x| ≤ |-x-y| + |y| := by simpa using a (-x) y
  cases e : T.f <;> simp only [e,Face.temporal,flux] at ht ⊢ <;>
    first | contradiction | (simp only [ite_true,ite_false,reduceCtorEq]; first | exact a _ _ | exact b _ _)

theorem Data.bad_time (s : Data P R lam rec D) (ht : T.f.temporal = true)
    (bad : Bad P P.h₀ R lam T) (f : ¬ frozen R lam T) (m : ℕ) :
    P.h₀/2*T.width R ^ 2 ≤ due P R lam rec m T := by
  simp only [Bad,ht,if_true] at bad
  have l := s.density ht
  dsimp only at l
  have t := flux_le s.p (s.width T) lam
  have c := mul_le_mul_of_nonneg_right (show tol P ≤ P.h₀/2 by
      exact (min_le_right ..).trans (by linarith [s.p])) (sq_nonneg (T.width R))
  have b := bill_nn s.p R lam rec m T
  have d : 0 ≤ 2*(KP R rec T:ℝ) := by positivity
  have p := mul_nonneg s.p.le (sq_nonneg (T.width R))
  unfold due
  rcases bad with q|q|q
  · linarith only [c,p,b,l,t,q]
  · linarith only [c,p,b,t,q,d]
  exact (f ⟨ht,q⟩).elim

#print axioms Data.bad_time
end FH.Ts17
