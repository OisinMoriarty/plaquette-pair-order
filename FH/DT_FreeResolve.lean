/-
Pass from the free exponential moment to a linear count under a field and a parent mass lower bound.
-/
import FH.DT_FreeTilt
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

theorem pay {Y X A : ℝ} {Z W : ℝ≥0∞}
    (h : W ≤ er (Real.exp (Y + X))) (m : er (Real.exp (Y - A)) ≤ Z) :
    er (Real.exp (-(X + A))) * W ≤ Z := by
  apply le_trans (mul_le_mul_of_nonneg_left h (zero_le _))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -(X+A)+(Y+X) = Y-A by ring]
  exact m

theorem resolve {Y H M a r V : ℝ} {Z W W' : ℝ≥0∞}
    (hr : 0 ≤ r) (hV : 0 ≤ V) (hm : 0 ≤ M) (hH : 0 ≤ H)
    (large : 1 ≤ (a^2+r)*V)
    (h : W ≤ er (Real.exp (Y + H*((a^2+r)*V))))
    (h' : W' ≤ er (Real.exp (Y + H*((a^2+r)*V))))
    (m : er (Real.exp (Y-M*a^2*V)) ≤ Z) :
    let A := H*((a^2+r)*V) + M*a^2*V
    er A * Z + er (Real.exp (-A)) * (W + W') ≤ er ((H + M + 2)*((a^2+r)*V)) * Z := by
  dsimp only
  rw [mul_add (er (Real.exp _)) W]
  refine le_trans (add_le_add (le_refl _) (add_le_add (pay h m) (pay h' m))) ?_
  rw [← one_mul Z, ← add_mul, one_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le _)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ M*r*V by positivity])

def loss (τ H M : ℝ) := 2 / net τ * (H + M + 2)

theorem released {H M a r : ℝ} (hs : FH.KQ.Sup z Φ) (f : Seen F) (hn : 0 < net τ)
    (hr : 0 ≤ r) (hV : 0 ≤ Q.vol) (hm : 0 ≤ M) (hH : 0 ≤ H)
    (large : 1 ≤ (a^2+r)*Q.vol)
    (h : Zfree z ((2:ℝ) • b) .open_ Q lam ≤
      er (Real.exp (z.P.p * Q.vol + H*((a^2+r)*Q.vol))))
    (h' : expected z 0 Q lam (moment τ F) ≤
      er (Real.exp (z.P.p * Q.vol + H*((a^2+r)*Q.vol))))
    (m : er (Real.exp (z.P.p*Q.vol-M*a^2*Q.vol)) ≤ Zfree z b .open_ Q lam) :
    expected z b Q lam (fun ℓ => er (F ℓ)) ≤
      er (loss τ H M * ((a^2+r)*Q.vol)) * Zfree z b .open_ Q lam := by
  let A := H*((a^2+r)*Q.vol) + M*a^2*Q.vol
  have hA : 0 ≤ A := by unfold A; positivity
  refine (tilted_bound hs f hn hA).trans ?_
  unfold loss
  rw [mul_assoc (2 / net τ), ENNReal.ofReal_mul (by positivity : 0 ≤ 2/net τ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (resolve hr hV hm hH large h h' m) (zero_le _)

end Free
end FH.DT
#print axioms FH.DT.Free.released

