/-
Compare the tilted prefix at either of the two pin rates to the same zero-field, zero-rate prefix.
-/
import FH.CY_TWindow
import FH.C13_Tilt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (LCbrS CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

theorem rate_tilt (b : SBas D₀) (cst : CstF) (rk : FHG.RankRule) (Cl : ℝ)
    (hD : D₀.Good) (hF : Adm3 F) (a : ℝ) (hp : 0 ≤ p) :
    ∀ᶠ u : ℝ in atTop, ∀ q : Par, Bridge rk b cst Cl F q →
      ∀ (μ m S g : ℝ) (z : Fin 3 → ℝ), 1 ≤ S → InI (source b cst) F q S μ →
      FHG.Sub (source b cst) q.ε μ m → FHG.n3 z ≤ a*u^(-F.γ) →
      0 ≤ g → g ≤ 2*FHG.wd F u →
      (∀ i < stop F q u, Assured rk (source b cst) F q Cl μ m g i ∧
        Assured rk (source b cst) F q Cl μ m 0 i) →
      Delta (u^(-p)/3) ((source b cst).pref F q μ (stop F q u) (FHG.Fld.of z) g)
        ((source b cst).pref F q μ (stop F q u) FHG.Fld.zero 0) := by
  have hχ := (FHGR.exps9 hF.ok).1
  filter_upwards [shrink b cst rk Cl hF hχ (show 0 < (1/2:ℝ) by norm_num) hp,
    disk_eventual hF a,(tendsto_rpow_atTop hχ).eventually_ge_atTop 2] with u h l c
  intro q r μ m S g z hS hi hs hz g0 hg hc
  have hs' : g ≤ Real.exp (-(1/2*u^F.κs)) := by
    refine hg.trans ?_
    unfold FHG.wd
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp (1:ℝ)]) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [←r.ordinary hD hS hi hs (fun i e => (hc i e).2) z]
  exact h q r μ m S g _ hS hi hs g0 hs' hc fun _ e =>
    r.windowDisc (l _ (by rw [FHGR.of_nm];exact hz)) e

theorem commonTilt (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h4 : LCbrS D₀ b cst rk t4) :
    FH.C13.CommonTilt rk (source b cst) := by
  intro Cl hCl F hF hτ
  obtain ⟨T,hT⟩ := bridge hD h1 hLC h4 hCl hF hτ
  refine ⟨T,fun a _ => ?_⟩
  obtain ⟨d₀,w⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually
      (rate_tilt b cst rk Cl hD hF a zero_le_one))
  refine ⟨d₀,fun q hq μ m d z hd d1 hi hs hz hc => ?_⟩
  have g0 : 0 < FHG.wd F d := Real.exp_pos _
  exact w d hd q (hT _ hq) μ m d _ z d1 hi hs hz g0.le (by linarith) hc

#print axioms commonTilt
end FH.CY
