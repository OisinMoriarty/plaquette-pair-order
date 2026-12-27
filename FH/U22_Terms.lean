import FH.U22_Pins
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

structure Factors where
  L : ℕ
  A : ℝ
  B : ℝ
  M : ℝ
  V : ℝ

def factors (Y₀ : Fixd) (α B C M ε q₀ CA : ℝ) : Factors :=
  ⟨R12.radius Y₀ M,priceA α C ε CA,priceB B C M ε,M,pinConst α B q₀ CA⟩

structure Factors.Good (z : Factors) : Prop where
  a : 0 ≤ z.A
  b : 0 ≤ z.B
  m : 0 ≤ z.M
  v : 0 ≤ z.V

theorem factors_good (Y₀ : Fixd) (a : 0 < α) (b : 0 < B) (g : 0 < C)
    (m : 0 < M) (x : 0 < ε) (y : 0 < q₀) (z : 0 < CA) :
    (factors Y₀ α B C M ε q₀ CA).Good := by
  have h := factor_pos (C:=256*C) (by positivity) x
  have t : 0 < multiplier 0 := by norm_num [multiplier,fraction]
  have p := zero_lt_one.trans_le (pinPrice_one a b)
  constructor
  · simp only [factors,priceA]; unfold fixedA;positivity
  · simp only [factors,priceB]; unfold fixedB;positivity
  · exact m.le
  simp only [factors,pinConst];positivity

def total (z : Factors) (c : Case) (R : Patch) :=
  leftover R z.L (z.A*c.T) (z.B*c.D^3) c.P.σ c.a
    (z.M*c.D^3) (z.V*(c.a*c.D^2)) (4096*c.D^3)

#print axioms factors_good
end FH.U22
