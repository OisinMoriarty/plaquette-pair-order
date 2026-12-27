/- The actual witness score is measurable for arbitrary real tests. -/
import FH.V22_Linear
import FH.V22_Expected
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

def report (c : Case) (w : Wit) : Observer := ⟨c.P,w.Q,w.G,w.wall⟩

theorem read_meas (c : Case) (w : Wit) (Q : Box) (b : Vec) :
    RealFM (fun fl => reading c.P (w.h fl) Q b) := by
  intro n ev
  simp only [reading_dot _ _ _ b]
  refine Finset.measurable_sum _ (fun i _ => measurable_const.mul ?_)
  exact (report c w).intJ i Q n ev

theorem probe_meas (Y : Fixd) (c : Case) (w : Wit) (q : Vec → ℝ) (j : ℕ) (a : Ix → Vec)
    (B : ℝ) : RealFM (probe Y c w q j a B) := by
  intro n ev
  unfold probe score incrementRead readout
  refine ((Measurable.add ?_ ?_).sub measurable_const).sub measurable_const
  · exact measurable_const (a:=increment Y c * (w.h ⟨n,0,ev⟩).M)
  · exact Finset.measurable_sum _ fun i _ =>
      read_meas c w (cell w.Q (dyadic c j) (last j) i) (scale c (a i) - w.b) n ev

#print axioms probe_meas
end FH.V22
