/-
FH.Sc7_Side. A screened side exceeds any given constant once the torus threshold is chosen. The constant may be fixed before the field allowance.
-/
import FH.Tm7_Transfer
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
def group (F : FHG.Fix3) := T.XF F 2 1

theorem valid (hf : F.Ok) : FixOk (group F) := T.XF_ok hf (by norm_num) one_pos

theorem same (M : FHG.Model) (F : FHG.Fix3) (q : FHG.Par) (μ m : ℝ) :
    SameP (group F).P₀ (FHG.prm M F q μ m) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def bandG (F : FHG.Fix3) (g u : ℝ) :=
  Real.log (1/g) < FHG.cstar F.X.P₀ * u ^ F.ξ

theorem screened (hf : F.Ok) (hg : 0 < g) (hu : 0 < u) (hr : bandG F g u) :
    Screened F.X.P₀ (FHGR.Hof g) u := by
  rw [Screened,FHGR.Hof,if_neg hg.ne']
  have h0 : 0 < F.ξ := (FHGR.exps9 hf).2.1
  have m : 1 ≤ 4 * (F.X.P₀.K:ℝ)^2 + 8 := by nlinarith
  have s : FHG.cstar F.X.P₀ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos m (neg_nonpos.mpr h0.le)
  exact ENNReal.ofReal_le_ofReal ((le_of_lt hr).trans
    (mul_le_of_le_one_left (by positivity : 0 ≤ u ^ F.ξ) s))

theorem past (hf : F.Ok) (B : ℝ) :
    ∃ d₀ : ℕ, ∀ (d : ℕ), d₀ ≤ d → ∀ g u : ℝ, FHGR.G11 F d g →
      0 < u → bandG F g u → B ≤ u := by
  have z := (tendsto_rpow_neg_atTop hf.gpos).comp tendsto_natCast_atTop_atTop
  let a := FHG.cstar F.X.P₀ * B ^ F.ξ
  have n : 0 < Real.exp (-a)/2 := by positivity
  apply eventually_atTop.1
  filter_upwards [z.eventually (gt_mem_nhds n)] with d e g u dat hu hr
  change (d:ℝ)^(-F.γ) < Real.exp (-a)/2 at e
  have g0 : 0 < g := (Real.exp_pos _).trans_le dat.1
  have l : Real.log g < -a := (Real.log_lt_iff_lt_exp g0).mpr (by linarith [dat.2])
  by_contra! lt
  have x := Real.rpow_le_rpow hu.le lt.le (FHGR.exps9 hf).2.1.le
  have y := mul_le_mul_of_nonneg_left x (by unfold FHG.cstar;positivity : 0 ≤ FHG.cstar F.X.P₀)
  unfold bandG at hr
  rw [one_div,Real.log_inv] at hr
  unfold a at l
  linarith

#print axioms past
#print axioms screened
end FH.Sc7
