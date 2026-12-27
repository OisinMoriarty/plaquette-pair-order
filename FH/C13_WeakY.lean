/-
Field-uniform incidence. The support, reading and measurability results hold at every field.
-/
import FH.C13_Inputs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FH.RiskC FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF

section
open FHGR.U.W FHGR.U FHG
open FH.HI FH.PA FH.P FH.R6
variable [FHGR.U.Item3]
def ShapesY (M : FHG.Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ →
  ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m D g : ℝ, 1 ≤ D →
  InI M F q D μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
  ∀ y : FHG.Fld, (∀ X h mk,M.pref F q μ 0 y g X h mk = 0) ∧
  ∀ J, FH.RiskC.Shape (M.pref F q μ J y g)

theorem shapesY {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} 
    {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : ShapesY (modelP D (prefB D b cst)) := by
  obtain ⟨t, hm⟩ := FH.SY.prefB_meas hD (b := b) h1
  obtain ⟨t', hc⟩ := FH.SY.supp_range h1 b
  intro F hF hτ
  refine ⟨(t F).sup (t' F),fun q hq μ m S g hS hi hs g0 g1 y => ?_⟩
  have hsm : FHG.Sub (modelP0 D) q.ε μ (mP D q.ε μ) := by
    have i : m = mP D q.ε μ := hs.2
    rw [← i]; exact hs
  refine ⟨fun X h mk => prefB_zero _ _ X h mk,fun J => ?_⟩
  exact ⟨prefB_reads _ _ _,
    hm F hF hτ q hq.left μ _ S g hS hi hsm g0 g1 J y,
    fun h mk => (hc F hF hτ q hq.right μ _ J y g mk).1 h,
    fun X hX w mk => (hc F hF hτ q hq.right μ _ J y g mk).2 X hX w⟩

end

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

theorem weak_y [Item3] (hs : ShapesY M) (C : ℝ) : ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (D : ℝ) (J : ℕ) (g : ℝ), 1 ≤ D →
  InI M F q D μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ y : FHG.Fld, (∀ i < J, FHGR.C17 M F q C μ i y g) → Weak q.ε₀ (M.pref F q μ J y g) := by
  intro F hF hτ
  obtain ⟨t2, hs⟩ := hs F hF hτ
  obtain ⟨x0, x1, hx⟩ := stage_term (C := C) hF.ok.s.1
  have hρ := hF.ok.s.2.1
  set G := (1 - F.rh⁻¹)⁻¹ with hG
  have ρi : F.rh⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ρ0 : 0 < F.rh⁻¹ := inv_pos.2 (by linarith)
  have G0 : 0 < G := inv_pos.2 (by linarith)
  refine ⟨t2.sup ⟨0, fun _ _ _ e => max x0 (G / e), 1, one_pos⟩, fun q hq μ m D J g hD hμ hsub g0 g1 y hl => ?_⟩
  obtain ⟨z0, hsh⟩ := hs q hq.left μ m D g hD hμ hsub g0 g1 y
  have sh := hsh J
  have R := hq.right.R.2
  simp only [max_le_iff] at R
  have R0 := R0_pos hq
  have e0 := hq.e0.1
  -- the bounds of the stages
  have hb : ∀ i, ∃ β : Finset Cell → ℝ, i < J → (∀ X h mk, |M.pref F q μ (i + 1) y g X h mk - M.pref F q μ i y g X h mk| ≤ β X) ∧
      ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ (Rj F q i)⁻¹ := by
    intro i
    by_cases hi : i < J
    · obtain ⟨β, b1, b2⟩ := hl i hi
      refine ⟨β, fun _ => ⟨b1, fun z S hS => (b2 z S hS).trans ?_⟩⟩
      have r := FHGR.Rj_ge hF.ok R0.le i
      have r0 := Rj_pos hF.ok R0 i
      calc _ ≤ |C| * Rj F q i ^ (15 : ℝ) * Real.exp (-(Rj F q i ^ F.νt)) := by gcongr; exact le_abs_self _
        _ ≤ _ := hx _ (R.1.trans r)
        _ ≤ 1 * (Rj F q i)⁻¹ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by have : 0 ≤ Rj F q i ^ F.νt := by positivity
                                                                                      linarith)) (by positivity)
        _ = _ := one_mul _
    · exact ⟨0, fun h => absurd h hi⟩
  choose β hβ using hb
  have tel : ∀ n ≤ J, ∀ X h mk, |M.pref F q μ n y g X h mk| ≤ ∑ i ∈ Finset.range n, β i X := by
    intro n
    induction n with
    | zero => intro _ X h mk; rw [z0]; simp
    | succ n ih =>
      intro hn X h mk
      rw [Finset.sum_range_succ]
      have a := (hβ n (by omega)).1 X h mk
      have b := ih (by omega) X h mk
      have := abs_add_le (M.pref F q μ n y g X h mk) (M.pref F q μ (n + 1) y g X h mk - M.pref F q μ n y g X h mk)
      rw [add_sub_cancel] at this
      linarith
  refine ⟨sh,⟨fun X => ∑ i ∈ Finset.range J, β i X, fun X h mk => tel J le_rfl X h mk, fun z S hS => ?_⟩,?_⟩
  · calc ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * ∑ i ∈ Finset.range J, β i X = ∑ i ∈ Finset.range J, ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β i X := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun X _ => Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range J, (Rj F q i)⁻¹ := Finset.sum_le_sum fun i hi => (hβ i (Finset.mem_range.1 hi)).2 z S hS
      _ = q.R₀⁻¹ * ∑ i ∈ Finset.range J, F.rh⁻¹ ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by unfold Rj; rw [mul_inv, inv_pow]
      _ ≤ q.R₀⁻¹ * G := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hG, ← tsum_geometric_of_lt_one ρ0.le ρi]
          exact (summable_geometric_of_lt_one ρ0.le ρi).sum_le_tsum _ fun _ _ => by positivity
      _ ≤ q.ε₀ := by
          have := R.2; rw [div_le_iff₀ e0] at this
          rw [inv_mul_le_iff₀ R0]; linarith
  · exact hq.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ]))




#print axioms shapesY
#print axioms weak_y
end FH.C13
