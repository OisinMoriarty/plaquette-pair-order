import FH.U22_Dyadic
import FH.U22_Actual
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

theorem rate_bound (h : FixOk Y₀) (z : Z₀.Good) (p : 0 < c.D) (q : 0 < τ)
    (s : SameP Y₀.P₀ c.P) (amp : c.a = primary c)
    (r : R.r ≤ 2*c.D) (l : (2:ℝ)^R.m ≤ δ*c.D) :
    norm Y₀ c τ (total Z₀ c R) ≤
      weight Y₀ τ * axisPrice Z₀ c.D Y₀.P₀.γ Y₀.P₀.σ δ := by
  have y : 0 < c.a := amp_pos _ _ p
  have x : 0 < c.P.σ := s.2.2.1.symm ▸ h.g11.1
  have a := unit_pos p
  have t := R12.spread_pos (R12.ratioK_pos h) (by norm_num : (0:ℝ) < 1/8)
  refine le_trans (b:=norm Y₀ c τ (worst Z₀ c.a c.D c.P.σ (δ*c.D))) ?_ (le_of_eq ?_)
  · unfold norm
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (extreme z y p x r l) (by positivity)) (by positivity)
  rw [balance_eq _ _ p y q,amp,primary,s.2.1,s.2.2.1,axis_eq _ p]

#print axioms rate_bound
end FH.U22
