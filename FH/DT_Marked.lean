/-
The marked P-prior uses the same witness for admissibility and the asserted graph bound.
-/
import FH.U_FStmt
import FH.DT_D2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DT
open FH
def MarkedP (rk : RankRule) (X : Fixd) (Cp : ℝ) (S : State) (s : ℝ) : Prop :=
  ∃ (Φ : MPot) (p0 : ℝ), S.Φ = (fun Y h => Φ Y h []) ∧ |S.P.p - p0| ≤ |Cp| / s ∧
    FH.U.PotOkM S.P.ε₀ Φ ∧ FH.U.AssertPt rk X { S.P with p := p0 } S.Lam S.r₀ Φ (FH.U.τc s) s

/-- The full unit ball form used only to pass from zero tilt to the field of D.9. -/
def PerUnit (A : PriorPreds) (G : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ (C₃ C : ℝ) (m₀ : ℕ), ∀ (S : State) (D : ℝ), SOk P₀ c S → SPrior_D A c S D → Tori G c S D →
    ∀ m : ℕ, m₀ ≤ m → b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D →
      ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 →
        upper (Zper S.P (Ψ S) m w)
          (S.P.p * (m : ℝ)^3 + C₃ * V3_D.sq w * (m : ℝ)^3 + C * (m : ℝ)^(2+S.P.σ))
end FH.DT
