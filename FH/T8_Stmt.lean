/-
Grouped prescribed actions in a rectangular terminal cell. The lists in a group can be in arbitrary order. Different times in a group may be arbitrarily close, even equal, because the sites are disjoint.
-/
import FH.R7_D4c
import FH.HX_WT
import FH.DX_D14c
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

def gaps (δ : ℝ) : ℝ → ℝ → List (List Action) → Prop
  | t, T, [] => t + δ ≤ T
  | t, T, g :: G => ∃ u, t + δ ≤ u ∧ (∀ b ∈ g, t + δ ≤ b.t ∧ b.t ≤ u) ∧ gaps δ u T G

def stock (R : Finset Site) (n : ℤ) (G : List (List Action)) : Prop :=
  ∀ k : ℕ, |((n + sumDn (G.take k).flatten : ℤ) : ℝ) - R.card| ≤ (R.card : ℝ) / 4

structure Grouped (Q : Box) (lam : Record) (G : List (List Action)) (δ : ℝ) : Prop where
  perm : G.flatten.Perm lam.acts
  inside : ∀ b ∈ lam.acts, b.u.x ∈ Q.sites
  small : ∀ g ∈ G, 8 * g.length ≤ Q.sites.card
  diff : ∀ g ∈ G, g.Pairwise fun a b => a.u.x ≠ b.u.x
  gap : gaps δ Q.t0 Q.t1 G
  inv : stock Q.sites (count Q.sites lam.wlo) G
  lo : Mobile Q.sites lam.wlo
  hi : Mobile Q.sites lam.whi
  net : netCount Q lam = 0
  par : netParity Q lam = 0

def moves (M D : ℕ) : ℕ := 2 * (1 + M * (12 * D + 3)) + M * (20 * D)
def charge (τ δ : ℝ) (K n : ℕ) : ℝ :=
  (((n+1) * K : ℕ) : ℝ) * |Real.log (τ / 2 * (δ / (K + 1)))|

def GroupedKernel : Prop :=
  ∀ {P : Params} {Q : Box} {lam : Record} {D K n : ℕ} {G : List (List Action)}
    {δ E : ℝ} {Φ : History → ℝ},
    R7.Rect Q.sites D → 16 ≤ Q.sites.card → moves Q.sites.card D ≤ K → G.length ≤ n →
    0 < δ → Grouped Q lam G δ → (∀ h, -E ≤ Φ h) →
    lower (-(charge P.τ δ K n + (P.τ * |P.μ| * (2 * Q.vol) + E))) (Zcirc P 0 0 Φ Q lam)

end FH.T8
