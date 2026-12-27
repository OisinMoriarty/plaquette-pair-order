import FH.B86S_Input
import FH.B86S_Law
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.R6
noncomputable section
namespace FH.B86S

/-- Direct input at λ₀, without a residual interval hypothesis on the envelope. -/
theorem ready {D : Local} (hD : D.Good) (b : SBas D) {c : Cst} (hc : c.Ok)
    (m₀ : ℝ) (hm : 0 ≤ m₀) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
      ∀ ε, 0 < ε → ε ≤ Real.exp (-R₀) → ∀ P : Params, |P.τ * P.μ| ≤ m₀ →
      ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d → ∀ r : ℝ,
      let F := famC (F0B b ε P hor d J c.κ r)
      let E := envelope F (R₀/12)
      FH.R6.In5 (M := pmC d J P hor) (mGB d J) agB c (c.lam R₀ 0) 14 E ∧
      (∀ i, FH.R6.CN.LokS (Spn F) (E.lab i)) ∧
      ∀ i, (F.lab i).A ≤ (E.lab i).A := by
  obtain ⟨R₁, h1, h⟩ := initial b hD c hc 0 m₀ hm
  refine ⟨R₁, h1, fun R₀ hR ε e0 e P hP hor d J _ _ ed d4 r => ?_⟩
  obtain ⟨hz, he, hb⟩ := h R₀ hR ε e0 e P hP hor d J ed d4 r
  rw [add_zero] at he hb
  have hi := in5C hD b e0 P hor ed d4 c (by linarith [hc.k, le_max_right c.Ccl 0]) hc.s.2.2 r _ hb
  have hi' := in_envelope hi hz he
  exact ⟨hi', FH.CN.spn_lokS _ hi'.flag, hz⟩

theorem start_jet {κ k l C Γ A J B : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hk : 0 ≤ k) (hl : l ≤ k) (hκ : 1/2 ≤ κ) (hC : 0 ≤ C)
    (hΓ : 0 ≤ Γ) (hA : Γ ≤ A) (hB : 0 ≤ B) (hcost : 8^4*C ≤ Real.exp B)
    (hJ : J ≤ C * (1+k)^4 * Γ * Real.exp (-(κ*k))) :
    J ≤ A * Real.exp (B*m) * Real.exp (-((κ-1/2)*l)) := by
  apply slack hk hl hκ hC hΓ _ hJ
  rw [mul_comm (8^4*C)]
  exact mul_le_mul hA (hcost.trans (Real.exp_le_exp.mpr
    (le_mul_of_one_le_right hB (by exact_mod_cast hm)))) (by positivity) (hΓ.trans hA)

theorem start_clock {a b C B L δ J : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a ≤ b)
    (hc : C ≤ Real.exp L) (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hJ : J ≤ C * Real.exp (-(b*m)) * δ) :
    J ≤ m * (Real.exp (-(a*m)) * Real.exp (B*m)) * Real.exp L * δ := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : Real.exp (-(b*m)) ≤ m * (Real.exp (-(a*m)) * Real.exp (B*m)) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [mul_comm _ (Real.exp L)]
  exact hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul hc he (Real.exp_pos _).le
    (Real.exp_pos _).le) hd)
end FH.B86S
#print axioms FH.B86S.ready
#print axioms FH.B86S.start_jet
#print axioms FH.B86S.start_clock
