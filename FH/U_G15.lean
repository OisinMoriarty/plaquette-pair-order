/-
FH.U_G15: the derivations of FH.GR_15, FH.GR_15b for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_GStmt
import FH.GR_15b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {M : Model} {F : Fix3} {q : Par}
/-- NAMED. REPAIRED (Q_M.lean, `not_ExpM`): `m ∈ ∂p_∞(μ)`; for an arbitrary `m` the statement is false. Lemma B.8 (without normalisation, `z₀ ≤ 1`), Hölder, Campbell's formula and (B28): `∫ e^{c(K_o+G₁+G₂)} ≤ e^{CD³}`, `q' = D^{-2}/C_q`. -/
def ExpM (M : Model) : Prop := ∃ Cq > 0, ∃ c0 > 0, ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (Q : Box) (lam : Record) (ext : ExtM)
  (b : Fin 3 → ℝ) (z0 : ℝ), 1 ≤ Q.s → Q.IsCube → WallOk Q lam ext → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 → InI M F q Q.s μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ Q.s) →
  Zu M F q μ m Q.s z0 b ext Q lam (fun fl => er (Real.exp (c0 * Xo (Q.s ^ (-2 : ℝ) / Cq) fl))) ≤ er (Real.exp (C * Q.s ^ 3))
open Classical in
/-- NAMED, technical. The weight and the indicator of `𝓔` are measurable in the times. -/
def MeasG (M : Model) : Prop := ∀ (F : Fix3) (q : Par) (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (ext : ExtM) (Q : Box) (lam : Record), PotOkM q.ε₀ (Pref M F q μ D) →
  ∀ (n : ℕ) (ev : Fin n → FreeEvent), (Measurable fun ts : Fin n → ℝ => weight (prm M F q μ m) z0 b (PhiOnM (Pref M F q μ D) Q ext []) Q lam.wlo lam.whi lam.timed ts ev) ∧
    ∀ (Q' : Box) (D' Cq Ce : ℝ), MeasurableSet {ts : Fin n → ℝ | EvE Q' D' Cq Ce ⟨n, ts, ev⟩}
set_option maxHeartbeats 2000000 in
/-- **Lemma G.15** -/
theorem G15_of (hx : ExpM M) (hm : MeasG M) : G_15 M := by
  classical
  obtain ⟨Cq, hCq, c0, hc0, C, hC, hx⟩ := hx
  refine ⟨Cq, hCq, fun F hF hτ => ?_⟩
  obtain ⟨t, hx⟩ := hx F hF hτ
  refine ⟨t, fun e e0 e1 Ca => ?_⟩
  set A1 := (C + |Ca| + 1) / c0 with hA1
  have A10 : 0 < A1 := by positivity
  refine ⟨4096 * A1 / e, by positivity, 2048 / e, fun q hq μ m Q lam ext b z0 hD hQ hw hb z00 z01 hi hsub hP low => ?_⟩
  have big : 2048 ≤ e * Q.s := by rw [div_le_iff₀ e0] at hD; linarith
  have D1 : 1 ≤ Q.s := by by_contra h; nlinarith
  obtain ⟨l, m0, N, hl, N1, Nl, inn⟩ := shc_ok hQ e0 e1 big
  have ex := hx q hq μ m Q lam ext b z0 D1 hQ hw hb z00 z01 hi hsub hP
  set D := Q.s with hDd
  set qq := D ^ (-2 : ℝ) / Cq with hqq
  have me := hm F q μ m D z0 b ext Q lam hP
  have D3 : 1 ≤ D ^ 3 := one_le_pow₀ D1
  have Dp : 0 < D := by linarith
  -- abbreviation
  set I := fun f : FreeList → ℝ≥0∞ => Zu M F q μ m D z0 b ext Q lam f with hI
  have mono : ∀ {f g : FreeList → ℝ≥0∞}, (∀ fl : FreeList, StrictMono fl.2.1 → f fl ≤ g fl) → I f ≤ I g := fun h => Zu_mono h
  set A0 := (C + |Ca|) * D ^ 3 / c0 with hA0
  have A00 : 0 ≤ A0 := by positivity
  have Afin : I (fun _ => 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mono fun fl hs => ?_).trans ex)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc0.le (Xo_nn hs _)))
  -- the mean, from the exponential moment
  have mean : I (fun fl => er (Xo qq fl)) ≤ er (A0 + 1 / c0) * I fun _ => 1 := by
    have h1 : I (fun fl => er (Xo qq fl)) ≤ I fun fl => er A0 * 1 + er (Real.exp (-(c0 * A0)) / c0) * er (Real.exp (c0 * Xo qq fl)) := by
      refine mono fun fl hs => ?_
      rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add A00 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (c0 * (Xo qq fl - A0))
      have e2 : Real.exp (-(c0 * A0)) / c0 * Real.exp (c0 * Xo qq fl) = Real.exp (c0 * (Xo qq fl - A0)) / c0 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      rw [e2, ← sub_le_iff_le_add', le_div_iff₀ hc0]; linarith
    have h2 : (I fun fl => er A0 * 1 + er (Real.exp (-(c0 * A0)) / c0) * er (Real.exp (c0 * Xo qq fl))) =
        er A0 * I (fun _ => 1) + er (Real.exp (-(c0 * A0)) / c0) * I fun fl => er (Real.exp (c0 * Xo qq fl)) := by
      rw [hI]; dsimp only
      rw [Zu_add fun n ev => ((me n ev).1.mul_const _), Zu_smul ENNReal.ofReal_ne_top, Zu_smul ENNReal.ofReal_ne_top]
    refine h1.trans (h2.le.trans ?_)
    have ea : er (A0 + 1 / c0) = er A0 + er (1 / c0) := ENNReal.ofReal_add A00 (by positivity)
    rw [ea, add_mul]
    refine add_le_add_left ?_ _
    calc er (Real.exp (-(c0 * A0)) / c0) * I (fun fl => er (Real.exp (c0 * Xo qq fl))) ≤ er (Real.exp (-(c0 * A0)) / c0) * er (Real.exp (C * D ^ 3)) := mul_le_mul_left' ex _
      _ = er (1 / c0 * Real.exp (-(|Ca| * D ^ 3))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [div_mul_eq_mul_div, ← Real.exp_add, one_div, inv_mul_eq_div]; congr 2
        rw [hA0]; field_simp; ring
      _ ≤ er (1 / c0) * er (Real.exp (-(Ca * D ^ 3))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))) (by positivity))
      _ ≤ _ := mul_le_mul_left' low _
  set A := A0 + 1 / c0 with hA
  have Ap : 0 < A := by positivity
  have AA : A ≤ A1 * D ^ 3 := by
    rw [hA, hA0, hA1]
    have : 1 / c0 ≤ 1 / c0 * D ^ 3 := le_mul_of_one_le_right (by positivity) D3
    calc _ ≤ (C + |Ca|) * D ^ 3 / c0 + 1 / c0 * D ^ 3 := by linarith
      _ = _ := by ring
  have Np : (0 : ℝ) < N := by exact_mod_cast N1
  -- averaging over the shifts
  set S := Finset.range N ×ˢ Finset.range N with hS
  set Fs : ℕ × ℕ → FreeList → ℝ := fun s fl => Ws (fun g => logp (qq / g)) (fun x => logp (qq / dh x)) fl.2.1 (fun i => crs (shc Q e l m0 hl s) (fl.2.1 i) (fl.2.2 i))
    ((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)) with hFs
  have Fs0 : ∀ s fl, 0 ≤ Fs s fl := fun s fl => Ws_nn (fun _ => logp_nn _) (fun _ => logp_nn _) _ _
  have avg : ∑ s ∈ S, I (fun fl => er (Fs s fl)) ≤ er (2 * N * A) * I fun _ => 1 := by
    refine (Zu_sum S _).trans ?_
    have h1 : I (fun fl => ∑ s ∈ S, er (Fs s fl)) ≤ I fun fl => er (2 * N) * er (Xo qq fl) := by
      refine mono fun fl hs => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => Fs0 s fl, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Xo_eq hs]
      exact Ws_sum (fun _ => logp_nn _) (fun _ => logp_nn _) S _ _ fun i _ => few Q e l m0 hl N _ _
    refine h1.trans ?_
    rw [hI]; dsimp only
    have em : er (2 * N * A) = er (2 * N) * er A := ENNReal.ofReal_mul (by positivity)
    rw [Zu_smul ENNReal.ofReal_ne_top, em, mul_assoc]
    exact mul_le_mul_left' mean _
  obtain ⟨s, hs, hF1⟩ : ∃ s ∈ S, I (fun fl => er (Fs s fl)) ≤ er (2 * A / N) * I fun _ => 1 := by
    by_contra hcon
    push_neg at hcon
    have ne : S.Nonempty := ⟨(0, 0), by rw [hS]; simp; omega⟩
    refine absurd (ENNReal.sum_lt_sum_of_nonempty ne hcon) (not_lt.2 (avg.trans (le_of_eq ?_)))
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    have : ((S.card : ℕ) : ℝ≥0∞) = er ((N : ℝ) * N) := by
      rw [hS, Finset.card_product, Finset.card_range, ← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
    rw [this, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  refine ⟨_, inn s hs, ?_⟩
  -- Markov
  set E : FreeList → Prop := EvE (shc Q e l m0 hl s) D Cq (4096 * A1 / e) with hE
  have tl : 4 * A / N ≤ 4096 * A1 / e * D ^ 2 := by
    rw [div_le_iff₀ Np]
    calc 4 * A ≤ 4 * (A1 * D ^ 3) := by linarith
      _ = 4096 * A1 / e * D ^ 2 * (e * D / 1024) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Nl (by positivity)
  have bad : I (fun fl => if E fl then 0 else 1) ≤ er (1 / 2) * I fun _ => 1 := by
    have h1 : I (fun fl => if E fl then 0 else 1) ≤ I fun fl => er (N / (4 * A)) * er (Fs s fl) := by
      refine mono fun fl hs' => ?_
      split_ifs with h
      · exact zero_le _
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 4096 * A1 / e * D ^ 2 < Fs s fl := by
          by_contra h'; exact h (EvE_of hCq Dp hs' qq hqq (not_lt.1 h'))
        have := tl.trans this.le
        rw [div_le_iff₀ Np] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    refine h1.trans ?_
    rw [hI]; dsimp only
    rw [Zu_smul ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left' hF1 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp; ring
  have split : I (fun _ => 1) = I (fun fl => if E fl then 1 else 0) + I fun fl => if E fl then 0 else 1 := by
    rw [hI]; dsimp only
    rw [← Zu_add fun n ev => ?_]
    · congr 1; funext fl; split_ifs <;> simp
    · exact (me n ev).1.mul (Measurable.ite ((me n ev).2 _ _ _ _) measurable_const measurable_const)
  show I (fun _ => 1) ≤ 2 * I fun fl => if E fl then 1 else 0
  have k := split.le.trans (add_le_add_left bad _)
  have hh : er (1 / 2) * I (fun _ => 1) = I (fun _ => 1) / 2 := by
    have e2 : er (1 / 2) = 2⁻¹ := by
      show ENNReal.ofReal (1 / 2) = 2⁻¹
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [e2, ENNReal.div_eq_inv_mul]
  rw [hh] at k
  have k2 : I (fun _ => 1) / 2 ≤ I fun fl => if E fl then 1 else 0 := by
    have := tsub_le_iff_right.2 k
    rwa [ENNReal.sub_half Afin] at this
  calc I (fun _ => 1) = 2 * (I (fun _ => 1) / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := mul_le_mul_left' k2 _

end FHGR.U
#print axioms FHGR.U.G15_of
