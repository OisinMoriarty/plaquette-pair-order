/-
One choice of the G.16 constant. All ingredients depend only on the permitted parameters.
-/
import FH.RS16_Log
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

def coeff (P : Params) (Cq Ce C : ℝ) :=
  Real.log 16 + 10*Ce + sideC P Cq Ce + 10 + 5*(Rate P 5 + 2) +
    (3072*P.τ + 20000) + 10*Ce + C

theorem coeff_pos (P : Params) (Cq : ℝ) (he : 0 < Ce) (hc : 0 < C) :
    0 < coeff P Cq Ce C := by
  have := rate_nonneg P 5
  have := P.hτ
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold coeff sideC
  positivity

theorem total_le (P : Params) (κ : ℝ) (hD : 1 ≤ D) (hd : (d:ℝ) ≤ D)
    (hs : Q.sites.card ≤ d^2) (hq : 0 < Cq) (he : 0 < Ce) (hc : 0 < C) :
    total P D Cq Ce (2*(d:ℝ)^κ) d Q + C*D^2 ≤ coeff P Cq Ce C * D^2 * H d D κ := by
  obtain ⟨u,v,w⟩ := H_le d κ hD
  have τ := P.hτ
  have a := rate_nonneg P 5
  have y := mul_le_mul_of_nonneg_left u a
  have j : Rate P (5*(grid d).card) ≤ (Rate P 5 + 2) * H d D κ :=
    by linarith only [rate_le P hd hD,y,v]
  have dp : (d:ℝ)^2 ≤ D^2 := by gcongr
  have pp : D^2 ≤ D^2*H d D κ := le_mul_of_one_le_right (sq_nonneg _) u
  have wp : (Q.sites.card:ℝ) ≤ D^2*H d D κ :=
    (show (Q.sites.card:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast hs).trans (dp.trans pp)
  have si := side_le P d κ hD hq he
  have tx := mul_le_mul_of_nonneg_right wp (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))
  have sc := mul_le_mul_of_nonneg_left w (show 0 ≤ Ce*D^2 by positivity)
  have sm := mul_le_mul dp w (by positivity) (sq_nonneg _)
  have ra := mul_le_mul dp j (rate_nonneg _ _) (sq_nonneg _)
  have ft := mul_le_mul_of_nonneg_left (dp.trans pp) (show 0 ≤ 3072*P.τ + 20000 by positivity)
  have ct := mul_le_mul_of_nonneg_left pp (show 0 ≤ 10*Ce + C by positivity)
  rw [total,fullCharge,price,coeff,grid_card]
  rw [grid_card] at ra
  push_cast
  linarith only [si,tx,sc,sm,ra,ft,ct]

#print axioms total_le
end FH.RS16
