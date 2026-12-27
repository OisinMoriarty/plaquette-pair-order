/-
Uniform cost estimates for the short slots at the sides and in the terminal sweep.
-/
import FH.RS16_Core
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

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} 

variable {κ κ' C : ℝ}

def H (d : ℕ) (D κ : ℝ) := 1 + (d:ℝ)^κ + Real.log D

theorem H_le (d : ℕ) (κ : ℝ) (hD : 1 ≤ D) :
    1 ≤ H d D κ ∧ Real.log D ≤ H d D κ ∧ (d:ℝ)^κ ≤ H d D κ := by
  have a := Real.log_nonneg hD
  have b : 0 ≤ (d:ℝ)^κ := by positivity
  unfold H
  constructor
  · linarith
  constructor <;> linarith

theorem rate_le (P : Params) (hd : (d:ℝ) ≤ D) (hD : 1 ≤ D) :
    Rate P (5*(grid d).card) ≤ Rate P 5 + 2 * Real.log D := by
  have z : 0 < D := by linarith
  rw [Rate,grid_card,Rate,add_assoc]
  rw [add_le_add_iff_left]
  have a : ((5*d^2:ℕ):ℝ)+1 ≤ ((5:ℕ)+1:ℝ)*D^2 := by
    push_cast
    nlinarith [sq_le_sq₀ (Nat.cast_nonneg d) z.le |>.mpr hd]
  have u := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at u
  exact_mod_cast u

theorem scale_le (hq : 0 < Cq) (hD : 1 ≤ D) :
    |Real.log (scale D Cq)| ≤ 2*Real.log D + |Real.log Cq| := by
  have z : 0 < D := by linarith
  rw [scale,Real.log_div (by positivity) hq.ne',Real.log_rpow z]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg hD),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]

def sideC (P : Params) (Cq Ce : ℝ) :=
  5 * (Rate P 5 + Real.log 2 + Ce * (3 + Rate P 5 + |Real.log Cq|))

theorem side_le (P : Params) (d : ℕ) (κ : ℝ) (hD : 1 ≤ D) (hq : 0 < Cq) (he : 0 < Ce) :
    sideCharge P D Cq Ce ≤ sideC P Cq Ce * D^2 * H d D κ := by
  have a := rate_nonneg P 5
  have b := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  obtain ⟨u,v,_⟩ := H_le d κ hD
  have y := mul_le_mul_of_nonneg_left u (show 0 ≤ 1+Rate P 5+|Real.log Cq| by positivity)
  have j : 1+Rate P 5 + |Real.log (scale D Cq)| ≤ (3 + Rate P 5 + |Real.log Cq|)*H d D κ :=
    by linarith only [y,v,scale_le hq hD]
  have p : 1 ≤ D^2*H d D κ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) u
  unfold sideCharge sideC
  linarith only [mul_le_mul_of_nonneg_left p (add_nonneg a b),
    mul_le_mul_of_nonneg_left j (show 0 ≤ Ce*D^2 by positivity)]

#print axioms side_le
end FH.RS16
