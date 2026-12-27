/-
Restricted periodic upper and measurability domains for D.10.2 and D.10.3.
-/
import FH.KQ_R13
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.KQ
local notation "er" => ENNReal.ofReal

def rad (P : Params) (m : ℕ) : ℝ :=
  min ((m : ℝ)^(-P.γ)) ((m : ℝ)^(-P.δ) * (m : ℝ)^(-P.γ))

/-- D2 for the small tilts actually needed, on the pressure-correct states where G.14 is available. -/
def D2small (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ (C₃ C : ℝ) (m₀ : ℕ), ∀ (S : State) (D : ℝ), SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ m : ℕ, m₀ ≤ m → b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D →
      ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ rad S.P m →
        upper (Zper S.P (Ψ S) m w)
          (S.P.p * (m : ℝ)^3 + C₃ * V3_D.sq w * (m : ℝ)^3 + C * (m : ℝ)^(2+S.P.σ))

def Meas10 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ m₁ : ℕ, ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → m₁ ≤ m → MeasT (Ψ S) m

end FH.DT

