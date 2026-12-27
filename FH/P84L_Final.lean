/-
`MarkStep` from the matching of the slab tests alone. The constant is 23 + 256 τ,
the offset is any one which avoids the node times.
-/
import FH.P84L_Mark
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace FH.P84L
open FH FH.P84R Classical
open FHG (Fix3 Par Thr Model prm Pref)
open FHGR.U FHGR.U.W
open P84T (Loose)
variable {M : Model}

/-- The matching of the tests for all terminal states with large scales. -/
def Matching : Prop := ∀ (q : World) (ℓ : ℕ) (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)
  (δ : ℝ) (j : ℕ), FH.T.pull q.rk = P84T.actual → a.state.Terminal → 0 < δ → δ < 1 →
  Safe a.G δ → 1024 ≤ q.r₀ → 1024*(q.P.K:ℝ) ≤ q.ρ → j ∈ p.marks δ → Matched a p δ j

theorem mark_step [Item3] (loose : ∀ (F : Fix3) (q : Par) (μ : ℝ) (L : ℕ), Loose (Pref M F q μ L))
    (h : Matching) : MarkStep M := by
  intro F hF _ s₀
  refine ⟨⟨1024,fun _ _ _ _ => 1,1,one_pos⟩,fun b _ _ q c _ => ⟨23+256*F.X.P₀.τ,?_,
    8192*F.X.P₀.K^2,fun ε hε μ m L J hL hA a ter _ src p => ?_⟩⟩
  · have := F.X.P₀.hτ; positivity
  obtain ⟨δ,d0,d1,sf,_⟩ := safe a.G a.G
  refine ⟨δ,d0,d1,sf,fun j hj => ?_⟩
  have r0 : (1024:ℝ) ≤ q.r₀ := hε.Df.1.trans (reserve hε)
  have big : 1024*(F.X.P₀.K:ℝ) ≤ radius b L F.X.P₀.K := by
    have k : 256 ≤ (F.X.P₀.K:ℝ) := p.grid.big
    have s : 2*(F.X.P₀.K:ℝ)*radius b L F.X.P₀.K = _ := p.grid.scale
    have l := p.grid.low
    have g : 8192*(F.X.P₀.K:ℝ)^2 ≤ L := by exact_mod_cast hL
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*(F.X.P₀.K:ℝ) by linarith)
    rw [s]
    change (L:ℝ)/4 ≤ _ at l
    nlinarith
  exact mark_of a p hA.pot (loose F _ μ L) hA.even d0 d1 sf src hj
    (h _ _ a p δ j rfl ter d0 d1 sf r0 big hj)

#print axioms mark_step
end FH.P84L
