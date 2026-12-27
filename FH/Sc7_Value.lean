/-
FH.Sc7_Value. Uniform screened denominator with the original activity. This estimate even holds before multiplying by g to the absolute net count.
-/
import FH.Sc7_Lower
import FH.Sc7_Side
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {g : ℝ} {y : FHG.Fld} {Q : Box} {lam : Record}
set_option maxHeartbeats 1000000 in
theorem value [FHGR.U.Item3] (hf : F.Ok) (big : 8192 ≤ (F.X.P₀.B:ℝ))
    (h12 : FH.U.X.Need_B_12 (group F)) (M : FHG.Model) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : FHG.Par) (μ m : ℝ) (j : ℕ) (y : FHG.Fld) (g : ℝ)
      (ext : FHG.ExtM) (Q : Box) (lam : Record),
      |μ| ≤ 2 * q.ε₀ → |2*m| ≤ 6 → 0 ≤ q.ε₀ → q.ε₀ ≤ 1 →
      Tm7.norm q.ε₀ (M.pref F q μ j y g) → (∀ x l, M.pref F q μ j y g ∅ x l = 0) →
      0 < g → g < 1 → y.nm ≤ 1/4 → Q.IsCube → Q.s = u → bandG F g u →
      FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam → FHGR.U.ExtOk ext Q lam →
      E (-(floorC F.X.P₀.τ * u^3)) ≤ FHGR.Zact M F q μ m j y g ext Q lam := by
  filter_upwards [floor0 (valid hf) big h12,eventually_ge_atTop 256] with
    u k sz q μ m j y g ext Q lam p v h0 hb hn hz g0 g1 hy hc hs scr adm he
  subst u
  have gH : FHGR.Hof g = er (Real.log (1/g)) := if_neg g0.ne'
  have hl := Real.log_pos ((one_lt_div g0).mpr g1)
  have hH : FHGR.Hof g ≠ 0 := gH ▸ (ENNReal.ofReal_pos.mpr hl).ne'
  have e : gOf (FHGR.Hof g) = g := by
    rw [gH,gOf,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hl.le,
      one_div,Real.log_inv,neg_neg,Real.exp_log g0]
  have z := k _ Q lam _ ext (same M F q μ m) h0 hb p hc rfl hH
    (screened hf g0 (by linarith) scr) adm he
  rw [e] at z
  have pq : |μ| ≤ 2 := by linarith
  exact lower (P:=FHG.prm M F q μ m) (ext:=ext) (Φ:=M.pref F q μ j y g) hc sz adm.1.1 pq v g0.le g1.le hy h0 hb hz hn z

#print axioms value
end FH.Sc7
