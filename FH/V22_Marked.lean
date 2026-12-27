/- F.21 fixed-fraction comparison. Only dyadic cubes well inside prior scales are requested.
The pressure parameter is raised to the fixed parent-dependent power in both the trial and active slots. -/
import FH.X_F1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
local notation "er" => ENNReal.ofReal

def lifted (Y : Fixd) (c : Case) := c.D^Y.κ₁

def dyadic (c : Case) (j : ℕ) := c.D / 2^j

def scale (c : Case) (z : Fin 3 → ℝ) := fun i => c.D ^ (-c.P.γ) * z i

def MarkedAt (rk : RankRule) (Y : Fixd) (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ z, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ (S : Box) (lam : Record) (G : Graph) (Fl : List Flag),
    S.IsCube → S.s = dyadic (c n) j → Unrestr S lam → FH.U.GraphOk S G →
    (∀ i, (c n).Λ - S.s^(-(c n).P.δ) ≤ (G.edge i).charge) →
    FlagsOk (c n).P (c n).r₀ S.s S Fl →
    upper (Zw rk (c n).P (Real.exp (-(lifted Y (c n)))) (scale (c n) z) (c n).Φ
      .open_ S lam G (er (lifted Y (c n))) Fl fun _ => 1)
    ((c n).P.p * S.vol + ((c n).D ^ (-(c n).P.γ))^2 * S.vol * (q z + ε))

def Fixed (rk : RankRule) (Y : Fixd) (cq Cq : ℝ) : Prop :=
  ∃ Df0, ∀ c : ℕ → Case, FH.U.Sqv rk Y Df0 c → ∀ q, QOk q cq Cq → GAt Y c q → MarkedAt rk Y c q

end FH.V22
