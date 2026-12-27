/- The signed mandatory pin price cancels exactly when normalizing the transferred tests. -/
import FH.V22_Floor
import FH.V22_Tests
import FH.SH_KLaw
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

def score (Y : Fixd) (c : Case) (w : Wit) (j : ℕ) (a : Ix → Vec) (fl : FreeList) :=
  incrementRead Y c w j a fl - increment Y c * |(w.m:ℝ)|

def probe (Y : Fixd) (c : Case) (w : Wit) (q : Vec → ℝ) (j : ℕ) (a : Ix → Vec)
    (B : ℝ) (fl : FreeList) :=
  score Y c w j a fl - c.T*(qAvg q j a + B)

theorem expected (h : Sample rk c w) (u : Pressure rk Y c w q j a (ε/4))
    (l : Floor rk Y c w (B+ε/4)) :
    h.mean.E (fun fl => er (Real.exp (probe Y c w q j a (B+ε) fl))) ≤
      er (Real.exp (-(ε/2)*c.T)) := by
  let v := -(increment Y c * |(w.m:ℝ)|) - c.T*(qAvg q j a + (B+ε))
  have e (fl : FreeList) : er (Real.exp (probe Y c w q j a (B+ε) fl)) =
      er (Real.exp v) * er (Real.exp (incrementRead Y c w j a fl)) := by
    rw [expo];congr 2;unfold v probe score;ring
  simp only [e]
  rw [h.mean.smul,h.eq]
  refine (mul_le_mul_left' (ENNReal.div_le_div u l) _).trans ?_
  rw [div_eq_mul_inv,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ←Real.exp_neg,expo,expo]
  exact le_of_eq (by congr 2;unfold v;ring)

#print axioms expected
end FH.V22
