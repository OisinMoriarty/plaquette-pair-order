import FH.U22_Terms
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

def worst (z : Factors) (v D σ m₀ : ℝ) :=
  (2*D)^2*(3*(z.V*(v*D^2))) + 12*(2*D)*(z.M*D^3) +
  4*R12.fee z.L*(2*D)*(z.M*D^3) +
  (v⁻¹*((36*(2*D)*(z.A*(v^2*D^3)) + 3*(2*D)^2*v*(z.V*(v*D^2)))*(2*m₀) +
      36*(2*D)*(z.B*D^3)*(seriesC σ*(2*D)^σ)) + 4096*D^3*((2*D)/4*m₀*v)) +
  (2*D)*(z.M*D^3 + z.M*D^3)

theorem extreme (h : Z₀.Good) (p : 0 < c.a) (d : 0 < c.D) (x : 0 < c.P.σ)
    (r : R.r ≤ 2*c.D) (v : (2:ℝ)^R.m ≤ δ*c.D) :
    total Z₀ c R ≤ worst Z₀ c.a c.D c.P.σ (δ*c.D) := by
  have t := R.pos
  have y := R12.fee_pos Z₀.L
  have e := zero_le_one.trans (series_le x)
  have z := (pow_pos (by norm_num : (0:ℝ) < 2) R.m).le.trans v
  obtain ⟨a,b,m,y₀⟩ := h
  unfold total leftover plainFee edgeFee worst
  rw [show c.T = c.a^2*c.D^3 from rfl]
  gcongr

#print axioms extreme
end FH.U22
