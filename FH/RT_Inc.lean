/-
Summing the stage estimates in the weighted incidence norm, without the zero-pin support restriction.
-/
import FH.RT_Shape
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskT
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu FH.RiskC
open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W FHGR.U.X
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par} {P : Params}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j d : ℕ} {t : Thr} {Q : Box} {lam : Record}
variable {y : Fld} {ext : ExtM} {Φ : MPot}

theorem sum_stages [FHGR.U.Item3] (hF : FHGR.U.Adm3 F) (C : ℝ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
    ∀ (M : FHG.Model) (μ g : ℝ) (y : Fld) (J : ℕ),
    (∀ X h mk, M.pref F q μ 0 y g X h mk = 0) →
    FH.RiskC.Shape (M.pref F q μ J y g) → 
    (∀ i < J, FHGR.C17 M F q C μ i y g) →
    Weak q.ε₀ (M.pref F q μ J y g) := by
  obtain ⟨x0, _, hx⟩ := FHGR.U.stage_term (C := C) hF.ok.s.1
  have hρ := hF.ok.s.2.1
  set G := (1 - F.rh⁻¹)⁻¹ with hG
  have ρi : F.rh⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ρ0 : 0 < F.rh⁻¹ := inv_pos.2 (by linarith)
  have G0 : 0 < G := inv_pos.2 (by linarith)
  refine ⟨⟨0,fun _ _ _ e => max x0 (G/e),1,one_pos⟩,fun q hq M μ g y J z0 sh h => ?_⟩
  have R := hq.R.2
  simp only [max_le_iff] at R
  have R0 := R0_pos hq
  have e0 := hq.e0.1
  -- the bounds of the stages
  have hb : ∀ i, ∃ β : Finset Cell → ℝ, i < J → (∀ X h mk, |M.pref F q μ (i + 1) y g X h mk - M.pref F q μ i y g X h mk| ≤ β X) ∧
      ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ (Rj F q i)⁻¹ := by
    intro i
    by_cases hi : i < J
    · obtain ⟨β, b1, b2⟩ := h i hi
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



#print axioms sum_stages
end FH.RiskT
