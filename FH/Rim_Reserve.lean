/-
The adjusted exponent accommodates the ordinary LC2 inequality, the full
existing 3/4 per head, the 1/10 per edge, and the indicated error envelope.
-/
import FH.Rim_Rate
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Rim
open Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret d J} {b : ℕ → Ret d J} {Y : ℕ → Set ℝ}
  {a' : Ret d J} {Q : Box} {D X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

variable {G₁ : Finset (MkB d J)} {r : ℝ}
open Marked (countE)
open Tests (Input Scales total)

variable {C A L : ℝ} {Γ : FHG.Graph}

theorem room {K E : ℝ} (h0 : 0 ≤ E) (hEK : E ≤ K) (h : Scales s)
    (half : s.c.ccl ≤ 1/2) (hL : 0 ≤ L) (extra : A ≤ K/20 + (2/5) * L) :
    C + 3 * K / 4 + A + E / 10 + ((s.q.Λ + 1) * E - L) ≤
      C + exponent s (1/10) K L := by
  have h1 := mul_le_mul_of_nonneg_left hEK (show 0 ≤ s.q.Λ+1 by linarith [h.lam])
  have h2 := mul_le_mul_of_nonneg_right h.up (h0.trans hEK)
  have h3 := mul_le_mul_of_nonneg_right half hL
  unfold exponent
  linarith only [h1,h2,h3,hEK,extra]

omit [NeZero d] [NeZero J] in
theorem settle (h : Scales s)
    (half : s.c.ccl ≤ 1/2) (hL : 0 ≤ L) (hE : Γ.E ≤ countE G)
    (extra : A ≤ countE G / 20 + (2/5) * L)
    {D T Z Z₀ Z₁ : ℝ≥0∞}
    (h1 : T ≤ er (Real.exp (C + 3 * countE G / 4 + A)) * Z)
    (h2 : Z ≤ er (Real.exp ((Γ.E : ℝ) / 10)) * Z₀)
    (h3 : Z₀ ≤ er (Real.exp ((s.q.Λ + 1) * Γ.E - L)) * Z₁)
    (h4 : er (Real.exp C) * Z₁ ≤ D) :
    T ≤ D * ef (exponent s (1/10) (countE G) L) := by
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
    (zero_le _))) (zero_le _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (zero_le _))
  rw [← mul_assoc,← mul_assoc,mul_right_comm (er (Real.exp C))]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le _)
  unfold ef er
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (room (Nat.cast_nonneg _) (Nat.cast_le.mpr hE) h half hL extra))

end FH.RiskH.Rim
#print axioms FH.RiskH.Rim.settle
