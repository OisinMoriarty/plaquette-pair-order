/-
FH.DX_D20: Lemma D.20 (line 3502) in the repaired form `DR.D_20g` from Theorem D.14, Lemma D.8′, Lemma D.18 and one named core,
`Core_coarse20` (the pins on the coarse list, the tests of the adjusted record at `(D,H)` with doubled allowances, the coarse grid with zero transfers,
gluing). Operation A is not used by the text; `fill_cost` takes it as an argument because it is stated for all three kinds of cells.
-/
import FH.DX_Fill
import FH.DX_D19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- **Core_coarse20**. `M₀ = 2^e`, cells of side `D/M₀`, `a = a_D(H)`, `T = a²D³`. `C₅` before `M₀`. `N ≤ C_M(aD²+1)` pins with slots as in D.18. For all
slot times the adjusted record has a filling: roots of side `D` with the doubled tests at `T`, no inherited cells, anchors `≤ C_M/D²`, visited sums
`≤ C₅ M₀^{-σ}T` (test 5 and the added trace cost). No lower bound for a kernel is asserted. -/
def Core_coarse20 (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) (Ok : State → ℝ → Prop) : Prop := ∃ C₅ : ℝ, 0 ≤ C₅ ∧
  ∀ e : ℕ, ∃ CM Cm Csep Eg : ℝ, 0 ≤ CM ∧ 0 ≤ Cm ∧ 0 ≤ Eg ∧
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (H Hact : ℕ → ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext),
    (∀ n, H n ≠ ⊤ ∧ H n ≠ 0 ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Adm (R.S n).P (H n) (Q n) (lam n)) →
    ∀ᶠ n in atTop, let S := R.S n; let D := R.D n
      ∃ (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ), PinSlots S.P Csep (Q n) (lam n) u f s ∧
        (N : ℝ) ≤ CM * (amp S.P (H n) D * D ^ 2 + 1) ∧
        ∀ t ∈ slotSet Csep (Q n) s, ∃ F : Fill, F.nV = 0 ∧
          FillOk Pal S.P c Cm Csep (2 * S.P.h₀) 2 (8 ^ e) D (D / 2 ^ e) (CM / D ^ 2) (TT S.P (H n) D) (Q n).vol
            (C₅ * ((2 : ℝ) ^ (-P₀.σ)) ^ e * TT S.P (H n) D) F ∧
          FillGlue S F (Eg * (D ^ 2 * (1 + Real.log D) ^ 2)) (Zfree S 0 (ext n) (Q n) (addPins (lam n) u f t))

set_option maxHeartbeats 4000000 in
/-- **Lemma D.20 from its citations.** -/
theorem D_20g_of_citations {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (h14 : DR.D_14g A P₀ c Pal Ok)
    (h8 : D8at P₀ c Pal cH C₁ Cρ) (hA : DR.OpA1 P₀ c Pal) (h18 : D_18v P₀ c) (hcore : Core_coarse20 A P₀ c Pal Ok) : DR.D_20g A P₀ c Ok := by
  classical
  intro R hRO H Hact Q lam ext hH hlam hQ hadm ε hε
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  obtain ⟨Ch, hCh, A₀, hA₀, hfill⟩ := fill_cost hcH ⟨_, R.ok 0⟩ hOkM h14 h8 hA
  obtain ⟨C₅, hC₅, hcore⟩ := hcore
  obtain ⟨C18, h18⟩ := h18
  obtain ⟨e, he1⟩ : ∃ e : ℕ, Ch * C₅ * ((2 : ℝ) ^ (-P₀.σ)) ^ e ≤ ε / 8 := by
    have : Tendsto (fun e : ℕ => Ch * C₅ * ((2 : ℝ) ^ (-P₀.σ)) ^ e) atTop (𝓝 (Ch * C₅ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul _
    rw [mul_zero] at this
    obtain ⟨e, h⟩ := eventually_atTop.1 (this.eventually_le_const (show 0 < ε / 8 by positivity))
    exact ⟨e, h e le_rfl⟩
  obtain ⟨CM, Cm, Csep, Eg, hCM, hCm, hEg, hcore⟩ := hcore e
  obtain ⟨d₀, hd₀, hfill⟩ := hfill Cm Csep Eg 1 (ε / 8) (8 ^ e) e hCm hEg one_pos (by positivity)
  set τ' : ℝ := Real.log (Real.sqrt 2 * P₀.τ) with hτ'
  have hHa : ∀ n, Hact n ≠ ⊤ := by
    intro n
    rcases (hH n).2.2 with h | h
    · exact ne_top_of_le_ne_top (hH n).1 h.2.2
    · exact absurd h.1 (hH n).1
  have hlr : Tendsto (fun n => (lamD (R.S n).P (H n) (Hact n) (R.D n)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hlam
    simpa using this
  have hsq : Tendsto (fun n => CM / R.D n ^ 2) atTop (𝓝 0) := ((tendsto_pow_atTop two_ne_zero).comp R.top).const_div_atTop CM
  have hinv : Tendsto (fun n => Ch * CM ^ 2 * R.D n ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    have := (R.Dneg one_pos).const_mul (Ch * CM ^ 2); rwa [mul_zero] at this
  filter_upwards [hcore R hRO H Hact Q lam ext hH hQ hadm, R.top.eventually_ge_atTop d₀, hsq.eventually_le_const hA₀,
    hlr.eventually_le_const (show 0 < ε / (8 * (2 * CM + 1)) by positivity),
    log_small (g := P₀.γ) (by linarith [he.γhalf]) R |Csep| (|τ'| + |C18|) (show 0 < ε / (8 * (2 * CM + 1)) by positivity),
    hinv.eventually_le_const (show 0 < ε / 8 by positivity)] with n hn hdn hAn hlm hlg hsm
  obtain ⟨N, u, f, s, hsl, hN, hfl⟩ := hn
  have hok := R.ok n
  have hsame := hok.same
  have hD1 := R.one n
  set S := R.S n with hS
  set D := R.D n with hD
  have hD0 : 0 < D := by linarith
  set a := amp S.P (H n) D with ha
  have haγ : D ^ (-P₀.γ) ≤ a := by have := amp_ge (P := S.P) (H n) D; rwa [hsame.γ] at this
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) haγ
  set T := TT S.P (H n) D with hT
  have hTe : T = a ^ 2 * D ^ 3 := rfl
  have hT0 : 0 < T := by rw [hTe]; positivity
  have haD : D ^ (-P₀.γ) * D ≤ a * D := by gcongr
  have haD2 : 1 ≤ a * D ^ 2 := by
    calc (1 : ℝ) ≤ D ^ (2 - P₀.γ) := Real.one_le_rpow hD1 (by linarith [he.γhalf])
      _ = D ^ (-P₀.γ) * D ^ 2 := by rw [← Real.rpow_natCast D 2, ← Real.rpow_add hD0]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have hTge : D ^ (3 - 2 * P₀.γ) ≤ T := by
    calc D ^ (3 - 2 * P₀.γ) = (D ^ (-P₀.γ)) ^ 2 * D ^ 3 := by
          rw [← Real.rpow_natCast (D ^ (-P₀.γ)) 2, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast D 3, ← Real.rpow_add hD0]; congr 1; push_cast; ring
      _ ≤ _ := by rw [hTe]; gcongr
  have hT1 : 1 ≤ T := le_trans (Real.one_le_rpow hD1 (by linarith [he.γhalf])) hTge
  have hN2 : (N : ℝ) ≤ 2 * CM * (a * D ^ 2) := hN.trans (by nlinarith)
  -- the filling, for all slot times
  have hall : ∀ t ∈ slotSet Csep (Q n) s, lower (S.P.p * (Q n).vol - 3 * (ε / 8) * T) (Zfree S 0 (ext n) (Q n) (addPins (lam n) u f t)) := by
    intro t ht
    obtain ⟨F, -, y1, y2⟩ := hfl t ht
    have h := hfill S D hok (R.prior n) (hRO n) D (2 * S.P.h₀) 2 (CM / D ^ 2) T _ _ F _ hdn le_rfl (by linarith [hok.d1.h0pos]) le_rfl (by norm_num) le_rfl
      (by positivity) hAn (by
        rw [one_pow, one_mul, hsame.σ]
        exact (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith [he.s1])).trans hTge) y1 y2
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    have hc : ((F.nU + F.nV + F.nW : ℕ) : ℝ) ≤ 8 ^ e := by exact_mod_cast y1.card
    have e1 : (8 : ℝ) ^ e * ((CM / D ^ 2) ^ 2 * (D / 2 ^ e) ^ 3) = CM ^ 2 * D ^ (-(1 : ℝ)) := by
      have : (8 : ℝ) ^ e = (2 ^ e) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, Real.rpow_neg_one]; field_simp
    have e2 : ((F.nU + F.nV + F.nW : ℕ) : ℝ) * ((CM / D ^ 2) ^ 2 * (D / 2 ^ e) ^ 3) ≤ CM ^ 2 * D ^ (-(1 : ℝ)) := by rw [← e1]; gcongr
    have e3 := mul_le_mul_of_nonneg_left e2 hCh
    have e4 : ε / 8 ≤ ε / 8 * T := le_mul_of_one_le_right (by positivity) hT1
    have e5 := mul_le_mul_of_nonneg_right he1 hT0.le
    linarith
  have h6 := h18 S hok (hOkM _ _ (hRO n)) Csep (Hact n) (hHa n) (Q n) (lam n) (ext n) N u f s (by rw [(hQ n).1]; exact hD1)
    (fun b hb => ⟨((hadm n).2.1.1 b hb).1, ((hadm n).2.1.1 b hb).2.1, ((hadm n).2.1.1 b hb).2.2.1⟩) (hQ n).2.2 hsl _ hall
  refine le_trans ?_ h6
  rw [EReal.coe_le_coe_iff]
  have hlog : Real.log (Real.sqrt 2 * gOf (Hact n) * S.P.τ * (Q n).s ^ (-Csep)) = τ' - (Hact n).toReal - Csep * Real.log D := by
    have hg : gOf (Hact n) = Real.exp (-(Hact n).toReal) := by unfold gOf; rw [if_neg (hHa n)]
    have h2' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hτ := P₀.hτ
    rw [hg, hsame.τ, (hQ n).1, show Real.sqrt 2 * Real.exp (-(Hact n).toReal) * P₀.τ * D ^ (-Csep) =
      (Real.sqrt 2 * P₀.τ) * Real.exp (-(Hact n).toReal) * D ^ (-Csep) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hD0]
    ring
  rw [hlog]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hld : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hq : 2 * CM * (ε / (8 * (2 * CM + 1))) ≤ ε / 8 := by
    rw [show 2 * CM * (ε / (8 * (2 * CM + 1))) = ε / 8 * (2 * CM / (2 * CM + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  -- `N·H_act ≤ C λ_D T`
  have b1 : (N : ℝ) * (Hact n).toReal ≤ ε / 8 * T := by
    have hHe : (Hact n).toReal = (lamD S.P (H n) (Hact n) D).toReal * (a * D) := by
      unfold lamD
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), div_mul_cancel₀ _ (by positivity)]
    have : (0 : ℝ) ≤ (lamD S.P (H n) (Hact n) D).toReal := ENNReal.toReal_nonneg
    calc _ ≤ 2 * CM * (a * D ^ 2) * (ε / (8 * (2 * CM + 1)) * (a * D)) := by rw [hHe]; gcongr
      _ = 2 * CM * (ε / (8 * (2 * CM + 1))) * T := by rw [hTe]; ring
      _ ≤ _ := by gcongr
  have b2 : (N : ℝ) * (|Csep| * Real.log D + (|τ'| + |C18|)) ≤ ε / 8 * T := by
    calc _ ≤ 2 * CM * (a * D ^ 2) * (ε / (8 * (2 * CM + 1)) * (a * D)) := by
          refine mul_le_mul hN2 (hlg.trans ?_) (by positivity) (by positivity)
          gcongr
      _ = 2 * CM * (ε / (8 * (2 * CM + 1))) * T := by rw [hTe]; ring
      _ ≤ _ := by gcongr
  have b3 : -((N : ℝ) * (|Csep| * Real.log D + (|τ'| + |C18|))) ≤ N * (τ' - Csep * Real.log D) - C18 * S.P.ε₀ * N := by
    have c1 : Csep * Real.log D ≤ |Csep| * Real.log D := by gcongr; exact le_abs_self _
    have c2 := neg_abs_le τ'
    have he0 := hok.eps
    have he1 := hok.pot.small
    have c3 : C18 * S.P.ε₀ ≤ |C18| := by
      calc C18 * S.P.ε₀ ≤ |C18| * S.P.ε₀ := by gcongr; exact le_abs_self _
        _ ≤ |C18| * 1 := by gcongr
        _ = _ := mul_one _
    nlinarith
  have b4 : 0 ≤ (Hact n).toReal * mAbs (Q n) (lam n) := mul_nonneg ENNReal.toReal_nonneg (by unfold mAbs; positivity)
  have b5 : 0 ≤ ε * T := by positivity
  linarith

#print axioms D_20g_of_citations
end FH
