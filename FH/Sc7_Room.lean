/-
FH.Sc7_Room. The extra trial meets the original geometric and price conditions, with its actual phase law and relative depth.
-/
import FH.Sc7_Side
import FH.W_All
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

theorem room (hf : F.Ok) (hg : 0 < g) (hu : 0 < u) (hr : bandG F g u)
    (D : 17*2/F.X.d ≤ u)
    (x : FHGR.U.X.Tst7 rk M F q μ m Λ u Q lam G Fl e) :
    u / ratio (FHG.prm M F q μ m) ≤ e.r ∧
    Screened (FHG.prm M F q μ m) (FHGR.Hof g) e.r ∧ Q.deep e.x (1.3*e.r+17) := by
  have K0 : (256:ℝ) ≤ F.X.P₀.K := by exact_mod_cast hf.x.kk.2.1
  have r2 : u / (2 * (F.X.P₀.K:ℝ)^2) ≤ e.r :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [x.r2])
  have rp : 0 < e.r := lt_of_lt_of_le (by positivity) r2
  refine ⟨r2,?_,?_⟩
  · rw [Screened,FHGR.Hof,if_neg hg.ne']
    refine ENNReal.ofReal_le_ofReal ((le_of_lt hr).trans ?_)
    change _ ≤ e.r ^ F.X.P₀.ξ₁
    unfold FHG.cstar FHG.Fix3.ξ
    rw [Real.rpow_neg (by positivity),inv_mul_eq_div,← Real.div_rpow hu.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) (le_trans ?_ r2) (FHGR.exps9 hf).2.1.le
    exact div_le_div_of_nonneg_left hu.le (by positivity) (by nlinarith)
  have d0 := hf.x.dd.1
  have k8 := hf.x.kk.2.2
  rw [div_le_iff₀ d0] at k8 D
  have a : 8 * e.r ≤ F.X.d * u := calc
    _ ≤ (F.X.P₀.K * F.X.d) * e.r := mul_le_mul_of_nonneg_right k8 rp.le
    _ = F.X.d * (F.X.P₀.K * e.r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x.r1 d0.le
  exact U.W.deep_mono (by linarith : 1.3*e.r+17 ≤ F.X.d*u) x.deep

#print axioms room
end FH.Sc7
