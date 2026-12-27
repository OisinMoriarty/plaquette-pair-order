import FH.U22_Rate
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

theorem faith (h : Prepared Y₀ c w β γ α B C M ε)
    (p : 0 < q₀) (a : 0 < CA) (q : w.A c γ ≤ CA*c.T)
    (hh : c.H = ⊤ ∨ β = q₀*c.a*c.D) (z : Reach Y₀ c u)
    (x : w.Q.deep X₀ (Y₀.d*c.D)) (t : 0 < τ) (s : Stage c u Y₀.d L (2^m))
    (amp : c.a = primary c) (l : (2:ℝ)^m ≤ δ*c.D) (b : ∀ j < n, (2:ℝ)^m ≤ u/2^j)
    (d : ∀ j < n, weight Y₀ τ * axisPrice (factors Y₀ α B C M ε q₀ CA) c.D
      Y₀.P₀.γ Y₀.P₀.σ δ ≤ purse Y₀.P₀.σ j) :
    Fidelity rule c w h.law.sample.mean X₀ n (2^m) τ u := by
  intro ph j hj T ht W₀ k
  let R : Patch := ⟨W₀.along,W₀.tall,2*(u/2^j),m,k.left,k.right,
    mul_le_mul_of_nonneg_left (b j hj) (by norm_num)⟩
  have y : R12.Uses R W₀ (u/2^j) := ⟨rfl,rfl,rfl,k.sized,k.b⟩
  have e : R.r ≤ 2*c.D := mul_le_mul_of_nonneg_left
    ((div_le_self z.side.le (one_le_pow₀ (by norm_num))).trans z.parent) (by norm_num)
  have g := factors_good Y₀ h.law.quad h.law.skin h.law.area h.pos h.strength.pos p a
  have r := rate_bound h.fixed g z.base t h.law.same amp e l
  exact (actual h p a q hh z x t s k.fits y e).cost
    (r.trans (by rw [h.law.same.2.2.1]; exact d j hj))

#print axioms faith
end FH.U22
