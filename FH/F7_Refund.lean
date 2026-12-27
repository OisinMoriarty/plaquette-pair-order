/-
FH.F7_Refund. Apply the physical pressure theorem at the reduced charges and the increased premiums, including the gauge.
-/
import FH.F7_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {c : Case} {w : Wit}
    {Cb B C β γ : ℝ}

def OnBoxes (rk : RankRule) (X : FHG.Fix3) (Cs ps B C : ℝ) : Prop :=
  ∀ c, U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df →
    ∀ w s, (mesh 0:ℝ) ≤ w → w ≤ (1-X.X.cgap)*c.D → w ≤ s → FH.F8.Price X w c.H c.Hact →
    ∀ (Q : Box) (b : Fin 3 → ℝ) (lam : Record) (E : ExtM) (G : Graph) (Fl : List Flag),
    Large Q w → n3 b ≤ 1 → U.GraphOk Q G → (∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) →
    FlagsOk c.P c.r₀ s Q Fl → Unrestr Q lam → U.ExtOk E Q lam →
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) ≤
      er (Real.exp (c.P.p*Q.vol + B * n3 b^2 * Q.vol + C * (Q.vol*w^(-1+X.σ))))

theorem refund (a : Invariant rk) (pr : OnBoxes rk X Cs ps B C)
    (hx : FixOk (XF X Cs ps)) (x : Offer rk X c w β γ)
    (r : U.SPrior rk (XF X Cs ps) c) (df : 256 ≤ c.Df)
    (h : U.WitOk rk w c Cb) (d : 512 ≤ c.D) (hb : n3 w.b ≤ 1) :
    diff c.P c.D * units w.Q w.G w.Fl ≤ w.B + γ + B*n3 w.b^2 * w.Q.vol +
      C * (w.Q.vol*(3/4*c.D)^(-1+c.P.σ)) + level c.P c.D*w.Q.vol := by
  have d0 : 0 < c.D := by linarith
  have k : 0 < c.P.K := by
    rw [r.same.2.2.2.2.2.2.2.2.2]
    have := hx.kk.2.1;omega
  have dl : 0 < c.P.δ := by rw [same_δ r.same];unfold Params.δ;linarith [hx.g11.1]
  have r1 : 1 ≤ c.r₀ := (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*c.Λ^2)).trans r.par.2.2.1
  let y := diff c.P c.D
  have e := (mul_le_mul_left' x.floor (E (y*units w.Q w.G w.Fl - level c.P c.D*w.Q.vol))).trans
    (compare a d0 k h.flags r1 (diff_le dl d) (gOf x.pay) w.b c.Φ w.ext (FH.QG.SH.Gauge.strip w.wall) w.G x.test)
  have z : (mesh 0:ℝ) ≤ 3/4*c.D := by norm_num [mesh0,b₀];linarith
  have gap : X.X.cgap ≤ 1/4 := hx.gap.2.trans (min_le_right _ _)
  have side : 3/4*c.D ≤ (1-X.X.cgap)*c.D := mul_le_mul_of_nonneg_right (by linarith) d0.le
  have large : Large w.Q (3/4*c.D) := by
    rw [← h.cube.2];exact large_cube h.cube.1 (by rw [h.cube.2];exact d)
  have up := pr _ (FH.QG.SH.Gauge.prior r x.test x.pay) df _ _ z side le_rfl x.price w.Q w.b _ w.ext _ _
    large hb (lower_ok h.graph y) (graph_price d0 h.ch) (flag_price dl d0 h.flags) x.wall x.ext
  have t := e.trans up
  change E _ * E (c.P.p*w.Q.vol - w.B - γ) ≤
    E (c.P.p*w.Q.vol + B*n3 w.b^2*w.Q.vol + C*(w.Q.vol*(3/4*c.D)^(-1+X.σ))) at t
  rw [← BP.E_add] at t
  unfold E at t
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,Real.exp_le_exp] at t
  have eq : c.P.σ = X.σ := r.same.2.2.1
  rw [eq]
  change y * _ ≤ _
  linarith only [t]
#print axioms refund
end FH.F7
