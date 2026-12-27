/-
FH.Gc7_Den. The denominator follows without dividing by either a partition function or a rate.
-/
import FH.Gc7_Selected
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
theorem twice (x : ℝ) : E x + E x ≤ E (x+1) := by
  unfold E
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.add_one_le_exp 1,Real.exp_pos x])

theorem absorb {z p : ℝ≥0∞} (a : 16 ≤ A) (l : E S ≤ z)
    (h : z ≤ E (A/16) * p + E (S-2) + E (S-2)) : E (-(1/8 * A)) * z ≤ p := by
  have w := twice (S-2)
  rw [show S-2+1 = S-1 by ring] at w
  rw [add_assoc] at h
  have k := h.trans (add_le_add le_rfl w)
  have m := twice (S-1)
  rw [sub_add_cancel] at m
  have q := ENNReal.le_of_add_le_add_right (E_ne _) (m.trans (l.trans k))
  have g := k.trans ((add_le_add le_rfl q).trans
    (le_trans (le_of_eq (add_mul _ _ p).symm) (mul_le_mul_right' (twice _) _)))
  refine (mul_le_mul_left' g _).trans ?_
  rw [← mul_assoc,← BP.E_add]
  have y := E_le (show -(1/8*A)+(A/16+1) ≤ 0 by linarith)
  rw [BP.E_zero] at y
  exact mul_le_of_le_one_left (zero_le _) y

theorem denominator (hμ : |P.μ| ≤ 2) (hν : |P.ν| ≤ 6) (hy : y.nm ≤ 1/16)
    (h : Change Q lam.wlo lam.whi lam.timed Ψ Ξ 0 C)
    (hg : 0 ≤ g*Real.exp 1) (hg1 : g*Real.exp 1 ≤ 1) (hr : 0 ≤ r)
    (hh : ∀ x, |Ξ x| ≤ 3*Q.vol)
    (a : C + 1 ≤ A/32) (v : y.nm * (10*R + 8*Q.vol) ≤ 1) (ha : 16 ≤ A)
    (hl : E S ≤ mass Q (fixed P (g*Real.exp 1) Ξ Q lam))
    (hu : mass Q (fixed P (g*Real.exp 1 * Real.exp r) Ξ Q lam) ≤ E B)
    (eq : B - r * (A/64) ≤ S-2) (z : allowance P Q - R ≤ S-2) :
    E (-(1/8 * A)) * mass Q (fixed P (g*Real.exp 1) Ξ Q lam) ≤
      mass Q (unmarked P g y Ψ Q lam) := by
  refine absorb ha hl ?_
  have t := truncate P R (b:=0) (by simp [n3]) _ (bare_dom hμ hν hg hg1 hh lam)
  refine t.trans (add_le_add ((selected hν hy h hr a v g).trans
    (add_le_add le_rfl ((mul_le_mul_left' hu _).trans ?_))) (E_le z))
  rw [← BP.E_add]
  exact E_le (by linarith)
#print axioms denominator
end FH.Gc7
