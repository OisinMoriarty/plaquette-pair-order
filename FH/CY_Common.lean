/-
C.13 on the common range, including the empty-prefix case and uniform order of the choices.
-/
import FH.CY_Decay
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

omit [FHGR.U.Item3] in
theorem vacuous (hs : FHG.Sub (source b cst) q.ε μ m)
    (f : FHG.Fld) (g : ℝ) (h : 0 ≤ H) :
    Delta H ((source b cst).pref F q μ 0 f g) ((source b cst).pref F q μ 0 f 0) := by
  unfold source
  rw [FH.P.modelP_pref hs,FH.P.modelP_pref hs]
  refine ⟨fun _ => 0,⟨fun _ => le_rfl,fun _ _ _ => by simpa using h⟩,?_⟩
  intro X H mk _
  simp [R6.prefB_zero]

theorem shrink (b : SBas D₀) (cst : CstF) (rk : FHG.RankRule) (Cl : ℝ)
    (hF : Adm3 F) (hχ : 0 < χ) (ht : 0 < t) (hp : 0 ≤ p) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : Par), Bridge rk b cst Cl F q →
      ∀ (μ m S g : ℝ) (f : FHG.Fld),
      1 ≤ S → InI (source b cst) F q S μ → FHG.Sub (source b cst) q.ε μ m →
      0 ≤ g → g ≤ Real.exp (-(t*u^χ)) →
      (∀ i < stop F q u, Assured rk (source b cst) F q Cl μ m g i ∧
        Assured rk (source b cst) F q Cl μ m 0 i) →
      (∀ i < stop F q u, ‖FH.W.cx f‖ ≤ (thin (cq cst F q) (Cl+1)).del q.R₀ (i+1)) →
      Delta (u^(-p)/3) ((source b cst).pref F q μ (stop F q u) f g)
        ((source b cst).pref F q μ (stop F q u) f 0) := by
  filter_upwards [matching (exp_ok hF) hχ ht F.M₀,decay F.M₀ (211*F.rh) hχ ht hp,
    eventually_ge_atTop (0:ℝ)] with u hm e u₀
  intro q r μ m S g f hS hi hs g0 hg hc hy
  by_cases hk : stop F q u = 0
  · rw [hk]
    exact vacuous hs f g (by positivity)
  have hρ : 0 ≤ F.rh := by linarith [hF.ok.s.2.1]
  obtain ⟨hn,hk',hu⟩ := r.window hρ hk
  have g1 := hg.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  exact (r.compare hS hi hs g0 g1 (hm _ g0 hg) hc hy).mono
    ((growth hn _ hk' g0 hg).trans (e _ hn hu))

theorem common (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h4 : LCbrS D₀ b cst rk t4) :
    FH.C13.Common rk (source b cst) := by
  intro Cl hCl F hF hτ χ hχ t ht p hp
  obtain ⟨T,hT⟩ := bridge hD h1 hLC h4 hCl hF hτ
  obtain ⟨u₀,z⟩ := eventually_atTop.1 (shrink b cst rk Cl hF hχ ht hp)
  refine ⟨T,u₀,fun q hq μ m S u g hS hi hs hu g0 hg hc => ?_⟩
  have r := hT q hq
  exact z u hu q r μ m S g _ hS hi hs g0 hg hc
    (fun i _ => R6.CN.cx_zero_le r.ready.ctl.hc r.ready.ctl.r1 _)

#print axioms common
end FH.CY
