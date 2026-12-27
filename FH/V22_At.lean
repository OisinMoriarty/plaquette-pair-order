/- Monotonicity of the witness threshold and candidate law for the extra flag. -/
import FH.V22_Ratio
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
namespace Run
variable (a : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
include a

theorem at_threshold (h : D ≤ Df0) : Run rk Y D kmax cq Cq cs ws es q q₀ ℓ md gg := by
  have z := a.normal
  exact ⟨⟨⟨z.sq.old, fun n => ⟨(z.sq.pri n).old,(z.sq.pri n).F,h.trans (z.sq.pri n).df⟩⟩,
    z.rng,z.ok,z.capb,z.evm,z.lim,z.gauge,z.small⟩,
    a.positive,a.nonzero,a.cases,a.lower,a.density,a.sharp,a.tasks,a.fails⟩

theorem candidates (hy : FixOk Y) :
    ∀ᶠ n in atTop, (es n).cnd.Ok (cs n).P (cs n).D (Y.d/4) (1/8) (ws n).Q := by
  have z := a.normal.sq.old
  filter_upwards [z.top.eventually_ge_atTop (4000/Y.d)] with n hn
  exact (extra_cnd hy (z.pri n).same.2.2.2.2.2.2.2.2.2 hn (a.fails n).extra).1

#print axioms at_threshold
#print axioms candidates
end Run
end FH.V22
