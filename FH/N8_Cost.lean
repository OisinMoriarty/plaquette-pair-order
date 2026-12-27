/-
FH.N8_Cost. At the bottom of the price range the deterministic
wall charge is O(T), also in the screened band.
-/
import FH.F_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH
variable {X : Fixd} {P : Params} {Q : Box} {lam : Record} {H : ℝ≥0∞}

lemma xi_gap (hX : FixOk X) : X.P₀.ξ₁ < 1 - X.P₀.γ := by
  rw [Params.ξ₁, div_lt_iff₀ hX.g12.1]
  linarith [hX.g12.2.2, hX.g3]

lemma screened_cost (hX : FixOk X) (hs : SameP X.P₀ P) (hh : H ≠ 0)
    (sc : Screened P H Q.s) (h1 : 1 ≤ Q.s) :
    Q.s ^ P.ξ₁ * Q.s ^ (2 + 3 * P.σ) ≤ TT P H Q.s := by
  have h : 0 < Q.s := by linarith
  have p : 0 < P.p₁ := by rw [hs.2.2.2.2.2.1]; exact hX.g12.1
  rw [← Real.rpow_add h]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le h1 ?_) (T_screened p hh h sc)
  rw [same_ξ hs, hs.2.2.1, hs.2.2.2.2.1]
  linarith [hX.g11.1, hX.g11.2.2.2.2.1, hX.g4]

lemma price_gap (hX : FixOk X) (hs : SameP X.P₀ P) {D : ℝ} (h1 : 1 ≤ D) (H : ℝ≥0∞) :
    D ^ P.ξ₁ ≤ amp P H D * D := by
  have h : 0 < D := by linarith
  calc
    _ ≤ D ^ (-P.γ + 1) := Real.rpow_le_rpow_of_exponent_le h1 (by
      rw [same_ξ hs, hs.2.1]; linarith [xi_gap hX])
    _ = D^(-P.γ) * D := by rw [Real.rpow_add h, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h.le

theorem wall_cost (hX : FixOk X) :
    ∃ C > 0, ∀ P H Q lam, SameP X.P₀ P → 1 ≤ Q.s → (P.B : ℝ) ≤ Q.s → Q.IsCube →
      H ≠ 0 → Admitted P H Q lam →
      Q.s ^ P.ξ₁ * |(netCount Q lam : ℝ)| ≤ C * TT P H Q.s := by
  obtain ⟨C,hC,h⟩ := F_2_proved hX
  refine ⟨max C 6, lt_max_of_lt_left hC, fun P H Q lam hs h1 hb hq hh had => ?_⟩
  have h0 : 0 < Q.s := by linarith
  have a := amp_pos P H h0
  have t : 0 ≤ TT P H Q.s := by unfold TT; positivity
  obtain ⟨x,y⟩ := h P H Q lam hs h1 hb hq hh had
  by_cases sc : Screened P H Q.s
  · calc
      _ ≤ Q.s ^ P.ξ₁ * (C * Q.s ^ (2+3*P.σ)) := mul_le_mul_of_nonneg_left x (by positivity)
      _ = C * (Q.s ^ P.ξ₁ * Q.s ^ (2+3*P.σ)) := by ring
      _ ≤ C * TT P H Q.s := mul_le_mul_of_nonneg_left (screened_cost hX hs hh sc h1) hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) t
  · calc
      _ ≤ (amp P H Q.s * Q.s) * (6 * amp P H Q.s * Q.s ^ 2) :=
        mul_le_mul (price_gap hX hs h1 H) (y sc) (abs_nonneg _) (by positivity)
      _ = 6 * TT P H Q.s := by unfold TT; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) t

#print axioms wall_cost
end FH.N8
