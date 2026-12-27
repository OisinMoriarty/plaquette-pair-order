/-
FH.Ins_Budget. The graph estimate for every legal distinguished sublist, uniform over both pressure regimes.
-/
import FH.Ins_Bare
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

theorem within (h : MF.Setup rk X Cs ps c Cb C₀ K (3/4*c.D))
    (d : 512 ≤ c.D) (cube : w.Q.IsCube) (eq : w.Q.s = c.D)
    (hg : U.GraphOk w.Q w.G) (ch : ∀ e, c.Λ - c.D ^ (-c.P.δ) ≤ (w.G.edge e).charge)
    (hb : n3 w.b ≤ 1) (wall : Unrestr w.Q w.wall) (he : U.ExtOk w.ext w.Q w.wall) :
    Valid rk c w (cap c) (cost c w (MF.quad X Cb C₀ K) (MF.trim X C₀ K)) := by
  have large : Large w.Q (3/4*c.D) := by
    rw [← eq];exact F7.large_cube cube (by rw [eq];exact d)
  have d1 : 1 ≤ c.D := by linarith
  refine ⟨h.hm,h.prior.c11,MF.g_nonneg c,MF.g_le c,hb,cap_nn h.prior,?_⟩
  intro n ts ev new ht e
  unfold cap
  split_ifs with u
  · have a := insert_ok (Λ:=24) hg new ht e
    exact (small_charge h d a (price_ok (h.charge d1 ch) le_rfl) hb wall large).trans
      (BP.E_le (coarse h d u large))
  · have z : (mesh 0 : ℝ) ≤ 3/4*c.D := by norm_num [mesh0,b₀];linarith
    have a := insert_ok (Λ:=c.Λ) hg new ht e
    have l : 3/4*c.D ≤ c.D := by linarith
    have p : c.Λ - c.D ^ (-c.P.δ) ≤ c.Λ := sub_le_self _ (by positivity)
    have nf : FlagsOk c.P c.r₀ c.D w.Q [] := by constructor <;> simp
    unfold cost
    rw [show c.P.σ = X.σ from h.same.2.2.1]
    exact h.zw z l large hb a (price_ok ch p) nf wall he

#print axioms within
end FH.Ins
