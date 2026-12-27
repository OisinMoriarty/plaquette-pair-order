import FH.U22_Extreme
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

def base (z : Factors) := 144*z.A + 24*z.V + 2048
def sites (z : Factors) := 12*z.V
def moves (z : Factors) := (28+8*R12.fee z.L)*z.M
def sides (z : Factors) (σ : ℝ) := 72*z.B*seriesC σ*(2:ℝ)^σ

def weight (Y₀ : Fixd) (τ : ℝ) := R12.spread (R12.ratioK Y₀) (1/8) / τ

def balance (z : Factors) (v D σ δ : ℝ) :=
  base z * δ + sites z * D⁻¹ + moves z * (v⁻¹*D⁻¹) +
    sides z σ * (D^σ*(v⁻¹)^2*D⁻¹)

set_option maxHeartbeats 900000 in
theorem balance_eq (Y₀ : Fixd) (z : Factors) (hd : 0 < c.D)
    (p : 0 < c.a) (q : 0 < τ) (σ δ : ℝ) :
    norm Y₀ c τ (worst z c.a c.D σ (δ*c.D)) =
      weight Y₀ τ * balance z c.a c.D σ δ := by
  unfold norm weight worst balance base sites moves sides unit
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
  field_simp
  ring

#print axioms balance_eq
end FH.U22
