/-
An explicit sufficient exponent for the two-rate input is n+7. The prefix estimates are taken to order n+11.
-/
import FH.CY_PSmall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}
open FH.RiskC
variable {P : Params} {Φ Ψ Υ : FHG.MPot} {ε δ E r : ℝ} {z : Fin 3 → ℝ}

def decayP (d : ℝ) (n : ℕ) := d^(-(n:ℝ))

theorem decay_add {x : ℝ} (h : 0 < x) (n k : ℕ) :
    decayP x (n+k) * x^k = decayP x n := by
  unfold decayP
  rw [←Real.rpow_natCast,←Real.rpow_add h]
  push_cast
  ring_nf

theorem decay_bounds {x : ℝ} (h : 2 ≤ x) (n : ℕ) :
    decayP x (n+7) ≤ 1/128 ∧ 25*decayP x (n+7) ≤ decayP x n := by
  have x0 : 0 < x := by linarith
  have y : 128 ≤ x^7 := by
    exact (show (128:ℝ) = 2^7 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) h _)
  have z : 0 ≤ decayP x (n+7) := Real.rpow_nonneg x0.le _
  have u := mul_le_mul_of_nonneg_left y z
  rw [decay_add x0] at u
  have k : decayP x n ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))
  constructor <;> linarith

theorem decay_tor {F : FHG.Fix3} (h : 2 ≤ (d:ℝ)) (u : F.Cp ≤ d) (t : FHG.TorOk F d J) :
    tvol d J * decayP d (n+11) ≤ decayP d (n+7) := by
  have x : (J:ℝ) ≤ (d:ℝ)^2 := by
    rw [sq]
    exact t.2.2.2.trans (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _))
  have y : tvol d J ≤ (d:ℝ)^4 :=
    (mul_le_mul_of_nonneg_left x (sq_nonneg _)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right y (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
  rw [mul_comm]
  exact decay_add (by linarith : 0 < (d:ℝ)) (n+7) 4

theorem Per.remove {F : FHG.Fix3} (k : Per d J ε (decayP d (n+11)) Φ Ψ)
    (p : Per d J ε (decayP d (n+11)) Υ Ψ) (g0 : 0 ≤ g)
    (u : F.Cp ≤ d) (v : FHG.TorOk F d J)
    (t : |Real.log (FHG.Zper P (2*g) (FHG.Fld.of z) Υ d J).toReal -
      Real.log (FHG.Zper P g (FHG.Fld.of z) Φ d J).toReal| ≤ decayP d (n+7)) :
    |Real.log (FHG.Zper P g (FHG.Fld.of z) Φ d J).toReal -
      Real.log (FHG.Zper P 0 (FHG.Fld.of z) Ψ d J).toReal| ≤ decayP d n := by
  have a : 2 ≤ (d:ℝ) := by exact_mod_cast k.hd
  obtain ⟨b,c⟩ := decay_bounds a n
  exact (k.log p g0 (by unfold tvol decayP; positivity) (decay_tor a u v) b t).trans c

#print axioms Per.remove
end FH.CY
