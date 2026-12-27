/-
The conclusion is the original C.13 Common on the original prefix,
at precisely the same rate. Only free exterior clocks were restricted.
-/
import FH.Clip_NP_Cycle_Compare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.C Classical FH.CY FH.RiskH.NP.Part
open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

omit [FHGR.U.Item3] in
theorem Path.window (r : Path rk b cst Cl F q) (hρ : 0 ≤ F.rh)
    (hk : stop F q u ≠ 0) :
    let k := stop F q u
    let n : ℝ := sid (FHG.Rj F q k)
    1 ≤ n ∧ (k:ℝ) ≤ n ∧ n ≤ 211 * F.rh * Real.log (2+u)^F.M₀ := by
  intro k n
  have kn : 200 * FHG.Rj F q k ≤ n := (sid_ge _).1
  have kr := r.r2 k
  have kk : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have kw : (2:ℝ)^k ≤ FHG.Rj F q k := by
    rw [←r.radius]
    exact r.ready.ctl.weight _
  refine ⟨by linarith,by linarith,?_⟩
  have s : n ≤ 211 * FHG.Rj F q k := by
    dsimp only [n,sid]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * FHG.Rj F q k by linarith)]
  refine s.trans ?_
  have h : k-1 < stop F q u := Nat.sub_lt (Nat.pos_of_ne_zero hk) (by norm_num)
  have hs : FHG.Rj F q k = F.rh * FHG.Rj F q (k-1) := by
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    unfold FHG.Rj
    rw [show F.rh^k = F.rh^((k-1)+1) by rw [Nat.sub_add_cancel hk'],pow_succ]
    ring
  rw [hs,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (stop_small h) (by positivity)


theorem shrink (b : SBas D₀) (cst : CstF) (rk : FHG.RankRule) (Cl : ℝ)
    (hF : Adm3 F) (hχ : 0 < χ) (ht : 0 < t) (hp : 0 ≤ p) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : Par), Path rk b cst Cl F q →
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
    (hLC : CstLC D₀ cst t1) (h4 : SimplePath.Paired D₀ b cst rk t4) :
    FH.C13.Common rk (source b cst) := by
  intro Cl hCl F hF hτ χ hχ t ht p hp
  obtain ⟨T,hT⟩ := Cycle.bridge hD h1 hLC h4 hCl hF hτ
  obtain ⟨u₀,z⟩ := eventually_atTop.1 (Cycle.shrink b cst rk Cl hF hχ ht hp)
  refine ⟨T,u₀,fun q hq μ m S u g hS hi hs hu g0 hg hc => ?_⟩
  have r := hT q hq
  exact z u hu q r μ m S g _ hS hi hs g0 hg hc
    (fun i _ => R6.CN.cx_zero_le r.ready.ctl.hc r.ready.ctl.r1 _)


theorem from_test {t3 : Fix3 → Thr} (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h3 : FH.CN.ChT D₀ b cst t3)
    (h4 : SimplePath.TestBridge D₀ b cst rk t4) :
    FH.C13.Common rk (source b cst) := by
  obtain ⟨t,v⟩ := SimplePath.of_test hD h1 h3 h4
  exact Cycle.common hD h1 hLC v

end FH.RiskH.NP.Cycle
#print axioms FH.RiskH.NP.Cycle.common
#print axioms FH.RiskH.NP.Cycle.from_test
