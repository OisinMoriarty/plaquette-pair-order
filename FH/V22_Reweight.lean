/- Comparison of the actual tilted restricted mass to the raised unrestricted pressure, including H = ∞. -/
import FH.V22_Charge
import FH.V22_Support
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

def shortList (Y : Fixd) (c : Case) (w : Wit) : List Flag := (trimmed (cut Y c) w).Fl
def extra (Y : Fixd) (c : Case) (w : Wit) := premium (dropped (cut Y c) w)

theorem reweight (hf : X.Ok) (hp : FH.U.SPrior rk (XF X Cs ps) c)
    (hc : Broad c) (hd : 1 < c.D) (hr : 8192 ≤ c.r₀) (ho : B9 c.P c.D c.H c.Hact)
    (hw : FH.U.WitOk rk w c 1) (hl : Admitted c.P c.H w.Q w.wall)
    (B : FreeList → ℝ≥0∞) :
    w.mass rk c (fun fl => er (Real.exp (increment (XF X Cs ps) c * (w.h fl).M)) * B fl) ≤
      er (Real.exp (extra (XF X Cs ps) c w)) *
      Zw rk c.P (raised (XF X Cs ps) c).g w.b c.Φ w.ext w.Q (FH.QG.SH.Gauge.strip w.wall)
        w.G (raised (XF X Cs ps) c).H (shortList (XF X Cs ps) c w) B := by
  let Y := XF X Cs ps
  let t := cut Y c
  have d : 0 < c.P.δ := by rw [same_δ hp.same];exact del hf
  rw [FH.QG.SH.Gauge.mass_eq,fee_split t, mul_assoc]
  have z := zw_strip rk c (trimmed t w) (raised Y c).H (raised Y c).g B
  unfold extra shortList
  refine mul_le_mul_left' ?_ _
  refine le_trans ?_ z.ge
  rw [zw_split]
  apply mul_le_mul_left'
  apply support_bill hd d ho
  intro fl a
  have p := pay Y c w fl (by linarith)
  have b := votes_drop rk c w t fl (H':=(raised Y c).H) fun f m y =>
    trial_same hf hp.same (hr.trans (hw.flags.scale f m).1) (hw.flags.inside f m) hl
      hw.graph.toGraphOk a hc ho.2 hd y rk
  have he := mul_le_of_le_one_left' (a:=er (Real.exp (increment Y c * (w.h fl).M)) * B fl)
    (hw.ev1 fl)
  refine (mul_le_mul_left' (mul_le_mul' b he) _).trans ?_
  rw [mul_left_comm (votes _ _ _ _ _),←mul_assoc]
  exact mul_le_mul_right' p _

#print axioms reweight
end FH.V22
