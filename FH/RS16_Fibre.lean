/-
A comparison for each pair of fixed core words. Both crossing and interior times are integrated exactly once.
-/
import FH.RS16_Fixed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

theorem fixed (ha : 0 ≤ h) (f : Frame Q d) (mG : MM G)
    (hD : 0 < D) (hq : 0 < Cq) (pay : Pay P z₀ β Φ h D Cq Ce Y d Q w v G) :
    Fixed P z₀ β Φ Q w v D Cq Ce ≤ er (Real.exp Y) * J 0 d G := by
  have q₀ : 0 ≤ Q.t0 := by rw [f.t];norm_num
  have q₁ : Q.t1 ≤ d := by linarith [f.hi]
  let W := fun (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) =>
    if (∀ i, FHGR.CrossEv Q (ev i)) ∧ Budget D Cq Ce (List.ofFn ts) then
      charge P β Q ev * kernel P z₀ β (PhiOpen Φ Q) Q w v ((demands Q true ts ev).map tm)
    else 0
  have cut : er (Real.exp (-Y)) * Fixed P z₀ β Φ Q w v D Cq Ce ≤ J 0 d G := by
    refine le_trans (pull_mul Q.t0 Q.t1 _ ENNReal.ofReal_ne_top W).le ?_
    refine peel mG (lat_meas Q) q₀ q₁ Set.countable_empty _ ?_
    intro n ts ev time _
    unfold W
    split
    · rename_i ok
      have i : ∀ i, lateral Q (ts i) (ev i) := fun i => ⟨time.2 i,ok.1 i⟩
      rw [ind_t i,one_mul]
      exact fix_inside ha f mG hD hq pay ⟨time,ok.1⟩ ok.2
    rw [mul_zero];exact zero_le _
  have z := mul_le_mul_of_nonneg_left cut (zero_le (er (Real.exp Y)))
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,ENNReal.ofReal_one,one_mul] at z
  exact z
#print axioms fixed
end FH.RS16
