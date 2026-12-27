/- Asymptotic pressure with all physical costs included. -/
import FH.V22_Scale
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

theorem rate_budget (hq : QOk q cq Cq) (v : Valid Z j a)
    (h : Frame rk Y c q Z j ε) (u : w.Q.IsCube) (l : w.Q.s = c.D)
    (d : 128 ≤ c.D) (p : 0 ≤ ε) (amp : c.a = primary c)
    (small : extra Y c w ≤ (primary c)^2 * w.Q.vol * ε)
    (t : 384*qSum q j a ≤ ε*c.D) :
    extra Y c w + rate c w.Q a q j ε ≤ c.P.p*w.Q.vol + c.T*(qAvg q j a + 13*ε) := by
  have f : Fits w.Q (dyadic c j) (last j) := ⟨u,(prod_side c j).trans l.symm,h.size⟩
  have x := scaled_sum hq h.size h.one a t
  have y := mul_le_mul_of_nonneg_left x (sq_nonneg (primary c))
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (box_volume u l d) p)
    (sq_nonneg (primary c))
  rw [rate_eq hq v f,show c.T = c.a^2*c.D^3 from rfl,amp]
  linarith only [h.toll w.Q,y,z,small]

def Pressure (rk : RankRule) (Y : Fixd) (c : Case) (w : Wit) (q : Vec → ℝ)
    (j : ℕ) (a : Ix → Vec) (ε : ℝ) :=
  w.mass rk c (fun fl => er (Real.exp (incrementRead Y c w j a fl))) ≤
    er (Real.exp (c.P.p*w.Q.vol + c.T*(qAvg q j a + ε)))

def StepTests (rk : RankRule) (Y : Fixd) (cs : ℕ → Case) (ws : ℕ → Wit)
    (q : Vec → ℝ) :=
  ∀ Z : Finset Vec, ∀ᶠ j in atTop, ∀ a, Valid Z j a →
    ∀ ε > 0, ∀ᶠ n in atTop, Pressure rk Y (cs n) (ws n) q j a ε

#print axioms rate_budget
end FH.V22
