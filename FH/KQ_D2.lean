/-
FH.KQ_D2. Only two consequences of (D2) are needed for D.13.
Pressure and the torus hypotheses are part of the actual domain throughout.
-/
import FH.KQ_Tor
import FH.DR_Upper
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.KQ
open FH FH.K

def D2at (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) (bmax : ℝ) : Prop := ∃ (C : ℝ) (m₀ : ℕ),
  ∀ (S : State) (D : ℝ), SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
  ∀ m : ℕ, m₀ ≤ m → b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D →
    upper (Zper S.P (Ψ S) m 0) (S.P.p * (m : ℝ) ^ 3 + C * (m : ℝ) ^ (2 + S.P.σ)) ∧
    ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ bmax → Zper S.P (Ψ S) m w ≠ ⊤

/-- The full periodic upper estimate suffices. R8 proves D2at directly. -/
theorem d2at_of {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst}
    {Ψ : State → ℕ → History → ℝ} {bmax : ℝ} (hb : 0 ≤ bmax)
    (d2 : D2per A P₀ c Ψ bmax) : D2at A G14 P₀ c Ψ bmax := by
  obtain ⟨C₃, C, h⟩ := d2
  refine ⟨C, 0, fun S D hS hp _ m _ hd hm hl => ?_⟩
  have a := h S D hS.toStateOk hp m hd hm hl
  exact ⟨by simpa [V3_D.sq] using a 0 (by simpa [V3_D.sq] using hb),
    fun w hw => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (up_iff.1 (a w hw))⟩

end FH.KQ
#print axioms FH.KQ.d2at_of
