/-
FH.GX8_Invoice. A common integral for the ordinary and the cap-time singularities. Its coefficient gains exp(−T/4) per selected move.
-/
import FH.GX8_Moves
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

def invoice (Q : Box) (T : ℝ) (n : ℕ) (s : Fin n → ℝ) (_ : Fin n → FreeEvent) :=
  E (-T/4)^n * mult 1 (slots Q) Q.t0 s

theorem invoice_ms (Q : Box) (T : ℝ) (n : ℕ) (e : Fin n → FreeEvent) :
    Measurable fun ts => invoice Q T n ts e :=
  measurable_const.mul ((mult_ms _ _ n).comp (measurable_const.prodMk measurable_id))

theorem check (Q : Box) (e : Fin n → FreeEvent) {t : ℝ}
    (h : t + (n:ℝ)*T/2 ≤ sumPeak 1 Q.t0 (slots Q) ts) :
    E (t/2) ≤ invoice Q T n ts e := by
  rw [invoice, mult]
  have a : E (-T/4)^n = E (n*(-T/4)) := by
    rw [E,E,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]
  rw [a,← BP.E_add]
  exact BP.E_le (by linarith only [h])

theorem invoice_int (Q : Box) (T : ℝ) (n : ℕ) (e : Fin n → FreeEvent) :
    (∫⁻ ts in Sx Q.t0 Q.t1 n, invoice Q T n ts e) ≤
      E (-T/4)^n * (E Q.len * er (scale 1 1 (slots Q)) ^ n) := by
  unfold invoice
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (BP.E_ne _))]
  have a := mult_simplex (slots Q) one_pos one_pos Q n
  rw [one_mul] at a
  exact mul_le_mul_left' a _
#print axioms invoice_int
#print axioms check
end FH.GX8
