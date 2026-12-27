/-
FH.Sc7_Compare. Recover the actual marked bound in the G.7 notation using the translated trial and opposite-field estimate.
-/
import FH.Sc7_Lower
import FH.Sc7_Room
import FH.Sc7_Numerator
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
variable {G : FHG.Graph} {Fl : List FHG.Flag} {e : FHG.Flag} {rkF : RankRule} {Λ : ℝ}
open FH.T (tF tG tX pull)
theorem compare [FHGR.U.Item3] (hf : F.Ok) (ho : Often rkF (group F))
    (M : FHG.Model) : ∀ᶠ u : ℝ in atTop,
    ∀ (q : FHG.Par) (μ m : ℝ) (j : ℕ) (y : FHG.Fld) (g : ℝ) (ext : FHG.ExtM)
      (Q : Box) (lam : Record) (G : FHG.Graph) (Fl : List FHG.Flag) (e : FHG.Flag),
      |μ| ≤ 2 → |2*m| ≤ 6 → 0 ≤ q.ε₀ → q.ε₀ ≤ 1 →
      Tm7.norm q.ε₀ (M.pref F q μ j y g) → (∀ x l, M.pref F q μ j y g ∅ x l = 0) →
      0 < g → g ≤ 1 → y.nm ≤ 1/4 → Q.IsCube → Q.s = u → WellFormed Q lam →
      lam.added = [] → bandG F g u → 26 ≤ q.Λ+1 → 1 ≤ q.r₀ →
      FHGR.U.X.Tst7 (pull rkF) M F q μ m (q.Λ+1) u Q lam G Fl e →
      E (-(floorC F.X.P₀.τ * u^3)) ≤ FHGR.Zact M F q μ m j y g ext Q lam →
      FHGR.Zwact (pull rkF) M F q μ m j y g ext Q lam G Fl
        (fun fl => e.prob (pull rkF) (FHG.prm M F q μ m) (FHGR.Hof g) ⟨Q,lam,G,fl,false⟩) ≤
        E (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (FHG.prm M F q μ m) (FHGR.Hof g) u)) *
          FHGR.Zact M F q μ m j y g ext Q lam := by
  have hx := valid hf
  have a := add_pos (positive F.X.P₀) one_pos
  filter_upwards [numerator hx ho a,eventually_ge_atTop (17*2/F.X.d),eventually_ge_atTop 1]
    with u high dp h1 q μ m j y g ext Q lam G Fl e p v h0 hb hn hz g0 g1 hy hc hs wf nil scr hΛ r1 h low
  subst u
  have up : 0 < Q.s := by linarith
  obtain ⟨r,b,z⟩ := room hf g0 up scr dp h
  let P := FHG.prm M F q μ m
  have s := same M F q μ m
  have k := high P s p v h0 hb Q (FHGR.Hof g) g y _ lam (tX ext) (tG G) (Fl.map tF)
    (q.Λ+1) q.r₀ (tF e) hn hz hc rfl r b g0.le g1 hy wf nil ((T.U.graphOk_iff Q G).mp h.ok)
    hΛ r1 h.ch ((T.flagsOk_iff _ _ _ _ _).mp h.fl) h.law z
  rw [T.zw_eq] at k
  have eq : (fun fl => FHG.skewF y fl * (tF e).prob rkF P (FHGR.Hof g)
      ⟨Q,lam,tG G,fl,false⟩) = fun fl => FHG.skewF y fl *
      e.prob (pull rkF) P (FHGR.Hof g) ⟨Q,lam,G,fl,false⟩ := by
    funext fl
    exact congrArg _ (T.prob_eq rkF P (FHGR.Hof g) e ⟨Q,lam,G,fl,false⟩)
  rw [eq] at k
  refine k.trans (le_trans ?_ (mul_le_mul_left' low (E _)))
  rw [← BP.E_add]
  have t : Q.s ^ (-F.X.P₀.δ) * TT P (FHGR.Hof g) Q.s ≤ Q.s^3 :=
    target_price hx s h1 (FHGR.Hof g)
  exact E_le (by dsimp [P] at *;linarith only [t,show 0 ≤ Q.s^3 by positivity])

#print axioms compare
end FH.Sc7
