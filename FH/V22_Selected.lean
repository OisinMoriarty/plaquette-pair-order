/- Pressure inequalities along selected histories. -/
import FH.V22_Ultra
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

open FH.QG.SH.MF.Tr
variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}
variable {U : Ultrafilter Trial} {R₀ R₁ : Trial → Prop}

namespace Selected
variable (h : Selected rk cs ws es j U)
include h

theorem top : Tendsto Prod.fst (U : Filter Trial) atTop :=
  (certain_top rk cs ws).mono_left h.accepts

theorem accept {G : Trial → Prop} (g : ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ a : Sample rk (cs n) (ws n), Risk a.mean (fun fl => G (n,fl)) ε) :
    ∀ᶠ v in (U : Filter Trial), G v := h.accepts g

theorem tests (t : Obeys rk Y cs ws q B) (Z : Finset Vec) :
    ∀ᶠ k in atTop, ∀ ε > 0,
      ∀ᶠ v in (U : Filter Trial), Answers Y (cs v.1) (ws v.1) q Z k (B+ε) v.2 := by
  filter_upwards [t Z] with k a ε e
  exact h.accept (a ε e)

end Selected

#print axioms Selected.tests
end FH.V22
