/-
FH.Ins_Regime. Use ordinary pressure when Λ is affordable. On shorter scales ε₀ and the shifted activity already fit the surface estimate.
-/
import FH.Ins_Transfer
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

def cap (c : Case) := if c.D ≤ Real.exp (c.Λ ^ 2) then (24:ℝ) else c.Λ

def cost (c : Case) (w : Wit) (B C : ℝ) :=
  c.P.p*w.Q.vol + B*n3 w.b^2*w.Q.vol + C*(w.Q.vol*(3/4*c.D)^(-1+c.P.σ))

theorem cap_nn (a : U.SPrior rk (XF X Cs ps) c) : 0 ≤ cap c := by
  unfold cap
  split
  · norm_num
  exact le_trans (by positivity) a.par.2.1

theorem eps (a : U.SPrior rk (XF X Cs ps) c) (h : c.D ≤ Real.exp (c.Λ ^ 2)) :
    3/4*c.D*c.P.ε₀ ≤ 256 := by
  have t : c.D*c.P.ε₀ ≤ 1 := by
    refine le_trans (mul_le_mul h a.par.2.2.2.2.1 a.par.2.2.2.1 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,Real.exp_le_one_iff]
    nlinarith [sq_nonneg c.Λ]
  linarith

theorem small_charge (h : MF.Setup rk X Cs ps c Cb C₀ K (3/4*c.D))
    (d : 512 ≤ c.D)
    (hg : U.GraphOk w.Q G) (hg' : ∀ e, 24 ≤ (G.edge e).charge)
    (hb : n3 w.b ≤ 1) (wall : Unrestr w.Q w.wall)
    (large : Large w.Q (3/4*c.D)) :
    blank rk c w G ≤ BP.E (F4.bE c.P Cb C₀ c.g w.b w.Q) := by
  have u : 1 ≤ 3/4*c.D := by linarith
  have p := h.bare G w.b hb w.Q (u.trans large.2.2) w.wall w.ext wall
    (fun e _ => (le_abs_self _).trans ((MF.displacement_le hg.toGraphOk hb e).trans (hg' e)))
  rw [MF.fixed_mass _ _ _ _ (show MF.plain w.wall from fun a ha => (wall a ha).1)] at p
  exact p

#print axioms eps
#print axioms small_charge
end FH.Ins
