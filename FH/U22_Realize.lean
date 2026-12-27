import FH.U22_Faith
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}
variable {Z₀ : Factors}

theorem realize (h : Prepared Y₀ c w β γ α B C M ε)
    (p : 0 < q₀) (a : 0 < CA) (q : w.A c γ ≤ CA*c.T)
    (hh : c.H = ⊤ ∨ β = q₀*c.a*c.D) (b : 96/Y₀.d ≤ Y₀.P₀.K)
    (x : ExtraOkv c w.Q (Y₀.d*c.D) f₀) (t : 0 < τ) (amp : c.a = primary c)
    (d₁ : 0 < δ) (d₂ : δ ≤ 1/(R12.ratioK Y₀*2^n)) (d₃ : 1 ≤ δ*c.D)
    (d : ∀ j < n, weight Y₀ τ * axisPrice (factors Y₀ α B C M ε q₀ CA) c.D
      Y₀.P₀.γ Y₀.P₀.σ δ ≤ purse Y₀.P₀.σ j)
    (v : Sample rule c w) (hu : u ∈ f₀.cnd.sides) :
    ∃ d : ℕ, 0 < d ∧ c.D/d ≤ 2/δ ∧ (d:ℝ) ≤ u ∧ Fidelity rule c w v.mean f₀.x n d τ u := by
  have y := T22.reach h.fixed b h.dpos h.law.same x hu
  obtain ⟨m,s,l,r⟩ := depth h.fixed y d₁ d₂ d₃ h.law.large (side h.fixed h.law.same x hu)
  exact ⟨_,s.pos,s.lo,s.hi,faith h p a q hh y x.2.1 t s amp l r d⟩

#print axioms realize
end FH.U22
