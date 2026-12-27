/-
FH.Ins_Gauge. Use the actual displaced pin activity. The bound keeps an exponential tilt on all pins.
-/
import FH.Ins_Budget
import FH.Ins_Intensity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.T FH.F8 FH.QG.SH
variable {X : FHG.Fix3} {Cs ps B C Cb C₀ K β γ : ℝ} {c : Case} {w : Wit}

variable {R Cw Z : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

def stripped (w : Wit) : Wit := { w with wall := Gauge.strip w.wall }

theorem displaced (hx : FixOk (XF X Cs ps)) (pr : MF.Window rk X Cs ps Cb C₀ K)
    (x : Gauge.Offer rk X c w β γ) (r : U.SPrior rk (XF X Cs ps) c) (df : 256 ≤ c.Df)
    (h : U.WitOk rk w c Cw) (d : 512 ≤ c.D) (hb : n3 w.b ≤ 1) :
    Valid rk (c.at x.test x.pay c.D) (stripped w) (cap c)
      (cost c w (MF.quad X Cb C₀ K) (MF.trim X C₀ K)) := by
  have z : 1 ≤ 3/4*c.D := by linarith
  have gap : X.X.cgap ≤ 1/4 := hx.gap.2.trans (min_le_right _ _)
  have side : 3/4*c.D ≤ (1-X.X.cgap)*c.D :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have y := pr _ (Gauge.prior r x.test x.pay) df _ z side x.price
  exact within (w:=stripped w) y d h.cube.1 h.cube.2 h.graph h.ch hb x.wall x.ext

theorem pay_gauge (x : Gauge.Offer rk X c w β γ)
    (u : Valid rk (c.at x.test x.pay c.D) (stripped w) (cap c) B)
    (p : ∀ n ev, Measurable fun ts => W n ts ev) (hf : Selects w.Q f W)
    (a : sumW w.Q (rate c.P (cap c)) W ≤ BP.E Z) :
    w.E rk c (fun fl => BP.E (β*(w.h fl).M) * f fl) ≤
      BP.E (reward w.Fl+B+Z-c.P.p*w.Q.vol+w.B+γ) := by
  apply x.expect
  have v : Zw rk c.P (gOf x.pay) w.b c.Φ w.ext w.Q (Gauge.strip w.wall) w.G x.test
      w.Fl f ≤ BP.E (reward w.Fl+B) * sumW w.Q (rate c.P (cap c)) W := transfer u p hf
  exact v.trans ((mul_le_mul_left' a _).trans_eq (BP.E_add ..).symm)
#print axioms displaced
#print axioms pay_gauge
end FH.Ins
