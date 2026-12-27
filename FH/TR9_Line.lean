/-
FH.TR9_Line: **Theorem C.12(d) on the abstract path model** (`compare_line`): the majorant (C25) at a real field `y₀` is transferred by Hölder's inequality to the complex
fields `y₀ + z e`, `|z| < ρ`, `ρ V ≤ const` (`maj_line`), the sum over the lists is taken there, and Cauchy's estimate gives the first derivatives. No axioms, no `sorry`.
-/
import FH.HY_S1
import FH.HY_Trace
import FH.TR9_Cx
import FH.TR9_Pot
open MeasureTheory FH.C FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.C FH.R6 FH.PF FH.PB FH.HY Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
/-- the density at the field `y` -/
def En (M : PM) (U : Pot M) (y : Fld) (ω : M.Hist) (G : ML M) : ℂ := M.w y ω * Complex.exp (U.tot y ω G)
section S
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hk : OkC ok) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (p : FH.R6.CN.Pre5 mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys)
include hM hk hc h1 h2 p hN md
/-- one field, any majorant; the largest radius `r₁` is a parameter -/
theorem sum_le' {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) {Zb : ℝ≥0∞} {Ct ct r₁ : ℝ} (hr : ∀ a i, (F.lab a).r i ≤ r₁) (hCt : Ct ≤ c.κ) (hct : c.c₀ ≤ ct) (hT : Maj M ok g (En M U y) Zb c.r₀ r₁ Ct ct) :
    Zb + ‖Zrep U F y - FH.C.Zper M g U y‖ₑ ≤ Zb * er (Real.exp (Fintype.card M.Cell * Real.exp (-(c.lam R₀ j * 2 ^ j)))) := by
  obtain ⟨⟨K, hE⟩, hS⟩ := FH.PF.CN.abs_pre hM hc h1 h2 p hN md hy
  have hr' : ∀ a i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ r₁ := fun a i => ⟨((p.lab a).2.2.2.2.2 i).1, hr a i⟩
  have κ0 : 0 ≤ c.κ := by linarith [hc.k, le_max_right c.Ccl 0]
  have bb := bk_sum (lam0 hc h1 j) p.B (m₀ := 2 ^ j) (fun a => by exact_mod_cast (p.lab a).2.1) (fun a => (p.lab a).1.A0) fun a => (p.lab a).1.conn.1
  exact top_gen hM hk md.ev hT hE hS (by linarith [hc.pos.2.2.1]) hCt hct (fun a => TL.of5 κ0 (p.lab a).1 (hr' a) hy) p.okm (by positivity) bb
/-- **the majorant at a nearby complex field.** `K` = half the number of moves -/
theorem maj_line {y₀ y : Fld} (hy₀ : ‖y₀‖ ≤ c.del R₀ j / 2) (hy : ‖y - y₀‖ ≤ c.del R₀ j / 4) {Zb : ℝ≥0∞} {r₁ A : ℝ} (hA : 0 ≤ A)
    (hT : Maj M ok g (En M U y₀) Zb c.r₀ r₁ c.Ccl c.ccl) (hZ : ∫⁻ ω, ‖En M U y₀ ω ∅‖ₑ ∂M.mu g ∅ = Zb)
    {K : M.Hist → ℝ} (mK : Measurable K) (hw : ∀ ω, ‖M.w y ω‖ ≤ ‖M.w y₀ ω‖ * Real.exp (‖y - y₀‖ * (10 * K ω + 2 * Fintype.card M.Cell)))
    (up : ∀ G, ∫⁻ ω, ‖M.w y₀ ω‖ₑ * er (Real.exp (K ω)) ∂M.mu g G ≤ er (Real.exp (A * Fintype.card M.Cell)))
    (low : er (Real.exp (-(A * Fintype.card M.Cell))) ≤ ∫⁻ ω, ‖M.w y₀ ω‖ₑ ∂M.mu g ∅)
    (he : e2S c R₀ j ≤ 1) (t1 : ‖y - y₀‖ * ((20 * A + 23) * Fintype.card M.Cell) ≤ 1) (t2 : 10 * ‖y - y₀‖ ≤ 1 / 2) :
    Maj M ok g (En M U y) (Zb * er (Real.exp 1)) c.r₀ r₁ (max c.Ccl 0) (c.ccl / 2) := by
  set V : ℝ := ((Fintype.card M.Cell : ℕ) : ℝ) with hV
  set t := ‖y - y₀‖ with ht
  have V0 : 0 ≤ V := Nat.cast_nonneg _
  have t0 : 0 ≤ t := norm_nonneg _
  have dp := del_pos hc h1 j
  have n0 : ‖y₀‖ ≤ c.del R₀ j := by linarith
  have tb : ∀ ω G, |(U.tot y₀ ω G).re| ≤ V := fun ω G => (Complex.abs_re_le_norm _).trans (FH.PF.CN.tot_bd hc h1 h2 p.c17 p.pot hN n0 ω G)
  have en : ∀ y ω G, ‖En M U y ω G‖ₑ = ‖M.w y ω‖ₑ * er (Real.exp (U.tot y ω G).re) := fun y ω G => by
    unfold En; rw [enorm_mul]; congr 1; rw [← ofReal_norm, Complex.norm_exp]
  obtain ⟨⟨K0, hE0⟩, -⟩ := FH.PF.CN.abs_pre hM hc h1 h2 p hN md n0
  have mE : ∀ G, Measurable fun ω => ‖En M U y₀ ω G‖ₑ := fun G => (hE0.meas.comp (measurable_id.prodMk measurable_const)).enorm
  have Zlow : er (Real.exp (-((A + 1) * V))) ≤ Zb := by
    rw [← hZ]
    calc er (Real.exp (-((A + 1) * V))) = er (Real.exp (-V)) * er (Real.exp (-(A * V))) := by
          refine Eq.trans ?_ (ENNReal.ofReal_mul (Real.exp_pos _).le); rw [← Real.exp_add]; congr 2; ring
      _ ≤ er (Real.exp (-V)) * ∫⁻ ω, ‖M.w y₀ ω‖ₑ ∂M.mu g ∅ := mul_le_mul_left' low _
      _ = ∫⁻ ω, er (Real.exp (-V)) * ‖M.w y₀ ω‖ₑ ∂M.mu g ∅ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := lintegral_mono fun ω => by
        dsimp only; rw [en, mul_comm]
        exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (tb ω ∅)).1]))) _
  have mom : ∀ G, (∃ X, ok X G) → ∫⁻ ω, ‖En M U y₀ ω G‖ₑ * er (Real.exp (K ω)) ∂M.mu g G ≤ Zb * er (Real.exp ((2 * A + 2) * V)) := fun G _ => by
    calc _ ≤ ∫⁻ ω, er (Real.exp V) * (‖M.w y₀ ω‖ₑ * er (Real.exp (K ω))) ∂M.mu g G := lintegral_mono fun ω => by
          dsimp only; rw [en, mul_comm ‖M.w y₀ ω‖ₑ, mul_assoc]
          exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (tb ω G)).2)) _
      _ = er (Real.exp V) * ∫⁻ ω, ‖M.w y₀ ω‖ₑ * er (Real.exp (K ω)) ∂M.mu g G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ er (Real.exp V) * er (Real.exp (A * V)) := mul_le_mul_left' (up G) _
      _ = er (Real.exp (-((A + 1) * V))) * er (Real.exp ((2 * A + 2) * V)) := by
          have q : ∀ a b : ℝ, er (Real.exp a) * er (Real.exp b) = er (Real.exp (a + b)) := fun a b => by
            refine (ENNReal.ofReal_mul (Real.exp_pos _).le).symm.trans ?_; rw [← Real.exp_add]
          rw [q, q]; congr 2; ring
      _ ≤ _ := mul_le_mul_right' Zlow _
  have H := holder_maj hM (E := En M U y) (a := (e2S c R₀ j + 2) * t * V) (by linarith [hc.pos.2.2.1]) hT (by linarith [hc.c0.1, hc.c0.2]) mE mK mom (ϑ := 10 * t) (by positivity) t2 fun ω G => by
    rw [en, en, ← ofReal_norm, ← ofReal_norm]
    have q := C23a_tot hc h1 p.pot p.c17 hN ω G (y := y₀) (h := y - y₀) hy₀ hy
    rw [add_sub_cancel] at q
    have q' := (Complex.abs_re_le_norm _).trans q
    rw [Complex.sub_re] at q'
    have q2 := (abs_le.1 q').2
    have m : ∀ a b : ℝ, 0 ≤ a → er a * er b = er (a * b) := fun a b ha => (ENNReal.ofReal_mul ha).symm
    show er ‖M.w y ω‖ * _ ≤ er _ * (er ‖M.w y₀ ω‖ * _ * _)
    rw [m _ _ (norm_nonneg _), m _ _ (norm_nonneg _), m _ _ (by positivity), m _ _ (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (‖M.w y₀ ω‖ * Real.exp (t * (10 * K ω + 2 * V))) * Real.exp ((U.tot y₀ ω G).re + e2S c R₀ j * t * V) :=
          mul_le_mul (hw ω) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = _ := by
        rw [show (e2S c R₀ j + 2) * t * V = e2S c R₀ j * t * V + t * (2 * V) by ring, show t * (10 * K ω + 2 * V) = t * (2 * V) + 10 * t * K ω by ring]
        simp only [Real.exp_add]; ring
  have le1 : (e2S c R₀ j + 2) * t * V + 10 * t * ((2 * A + 2) * V) ≤ 1 := by
    refine le_trans ?_ t1
    have a := mul_le_mul_of_nonneg_right he (mul_nonneg t0 V0)
    nlinarith [mul_nonneg t0 V0]
  intro G hG n x r a b d e
  refine (H G hG n x r a b d e).trans ?_
  exact mul_le_mul_right' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 le1)) _) _
set_option maxHeartbeats 1600000 in
/-- **Theorem C.12(d), first derivatives, and (C22)**; `f` = exact trace, `Fr` = `Z^Φ_per` along the line -/
theorem compare_line {y₀ e : Fld} (hy₀ : ‖y₀‖ ≤ c.del R₀ j / 2) (he1 : ‖e‖ ≤ 1) {Zb : ℝ≥0∞} {r₁ A ρ : ℝ} (hA : 0 ≤ A) (hr : ∀ a i, (F.lab a).r i ≤ r₁)
    (hT : Maj M ok g (En M U y₀) Zb c.r₀ r₁ c.Ccl c.ccl) (hZ : ∫⁻ ω, ‖En M U y₀ ω ∅‖ₑ ∂M.mu g ∅ = Zb)
    {K : M.Hist → ℝ} (mK : Measurable K)
    (hw : ∀ y, ‖y - y₀‖ < ρ → ∀ ω, ‖M.w y ω‖ ≤ ‖M.w y₀ ω‖ * Real.exp (‖y - y₀‖ * (10 * K ω + 2 * Fintype.card M.Cell))) (K0 : ∀ ω, 0 ≤ K ω)
    (up : ∀ G, ∫⁻ ω, ‖M.w y₀ ω‖ₑ * er (Real.exp (K ω)) ∂M.mu g G ≤ er (Real.exp (A * Fintype.card M.Cell)))
    (low : er (Real.exp (-(A * Fintype.card M.Cell))) ≤ ∫⁻ ω, ‖M.w y₀ ω‖ₑ ∂M.mu g ∅)
    (he : e2S c R₀ j ≤ 1) (hρ : 0 < ρ) (ρ1 : ρ ≤ c.del R₀ j / 4) (t1 : ρ * ((20 * A + 23) * Fintype.card M.Cell) ≤ 1) (t2 : 10 * ρ ≤ 1 / 2)
    (wd : ∀ ω, Differentiable ℂ fun z : ℂ => M.w (y₀ + z • e) ω)
    (hR : DifferentiableOn ℂ (fun z : ℂ => Zrep U F (y₀ + z • e)) (Metric.ball 0 ρ))
    {f Fr : ℝ → ℝ} (r1 : ∀ x : ℝ, |x| < ρ → Zrep U F (y₀ + (x:ℂ) • e) = f x) (r0 : ∀ x : ℝ, |x| < ρ → FH.C.Zper M g U (y₀ + (x:ℂ) • e) = Fr x) (eF : Fr 0 = Zb.toReal)
    {η : ℝ} (hη : η = Real.exp (Fintype.card M.Cell * Real.exp (-(c.lam R₀ j * 2 ^ j))) - 1) (hη2 : η ≤ 1 / 2) :
    0 < f 0 ∧ Zb ≠ 0 ∧ Zb ≠ ⊤ ∧ |f 0 - Zb.toReal| ≤ η * Zb.toReal ∧
    |deriv (fun x => Real.log (f x)) 0 - deriv (fun x => Real.log (Fr x)) 0| ≤ 32 * η / ρ ∧ |deriv (fun x => Real.log (f x)) 0| ≤ 24 / ρ := by
  set V : ℝ := ((Fintype.card M.Cell : ℕ) : ℝ) with hV
  have V0 : 0 ≤ V := Nat.cast_nonneg _
  have dp := del_pos hc h1 j
  have n0 : ‖y₀‖ ≤ c.del R₀ j := by linarith
  have η0 : 0 ≤ η := by rw [hη]; linarith [Real.one_le_exp (show 0 ≤ V * Real.exp (-(c.lam R₀ j * 2 ^ j)) by positivity)]
  have eη : Real.exp (V * Real.exp (-(c.lam R₀ j * 2 ^ j))) = 1 + η := by rw [hη]; ring
  obtain ⟨⟨K1, hE0⟩, -⟩ := FH.PF.CN.abs_pre hM hc h1 h2 p hN md n0
  have Zt : Zb ≠ ⊤ := by rw [← hZ]; exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hE0.bd ∅)
  have Zn : Zb ≠ 0 := by
    intro h
    rw [h] at hZ
    have m : Measurable fun ω => ‖En M U y₀ ω ∅‖ₑ := (hE0.meas.comp (measurable_id.prodMk measurable_const)).enorm
    have a := (lintegral_eq_zero_iff m).1 hZ
    have b : ∫⁻ ω, ‖M.w y₀ ω‖ₑ ∂M.mu g ∅ = 0 := by
      rw [lintegral_eq_zero_iff (md.wm y₀).enorm]
      filter_upwards [a] with ω hω
      have : M.w y₀ ω * Complex.exp (U.tot y₀ ω ∅) = 0 := by simpa [En] using hω
      simpa [Complex.exp_ne_zero] using this
    rw [b] at low
    exact absurd low (not_le.2 (ENNReal.ofReal_pos.2 (Real.exp_pos _)))
  have Zp : 0 < Zb.toReal := ENNReal.toReal_pos Zn Zt
  have κ1 : max c.Ccl 0 ≤ c.κ := by linarith [hc.k]
  have s0 := sum_le' hM hk hc h1 h2 p hN md n0 hr ((le_max_left _ _).trans κ1) (by linarith [hc.c0.1, hc.c0.2]) hT
  have a0 := r1 0 (by rw [abs_zero]; exact hρ)
  have b0 := r0 0 (by rw [abs_zero]; exact hρ)
  rw [Complex.ofReal_zero, zero_smul, add_zero] at a0 b0
  have val : |f 0 - Zb.toReal| ≤ η * Zb.toReal := by
    rw [a0, b0, eF, ← Complex.ofReal_sub, eη] at s0
    have k := ENNReal.toReal_mono (ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top) s0
    rw [ENNReal.toReal_add Zt enorm_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), toReal_enorm, Complex.norm_real, Real.norm_eq_abs] at k
    linarith
  -- the line
  have ln : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖(y₀ + z • e) - y₀‖ < ρ := fun z hz => by
    rw [add_sub_cancel_left, norm_smul]
    have : ‖z‖ < ρ := by simpa using hz
    exact (mul_le_of_le_one_right (norm_nonneg _) he1).trans_lt this
  have nl : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖y₀ + z • e‖ < c.del R₀ j := fun z hz => by
    have := norm_add_le y₀ ((y₀ + z • e) - y₀)
    rw [add_sub_cancel] at this; linarith [ln z hz]
  have e3' : Real.exp 1 ≤ 4 := by
    have h := Real.one_sub_le_exp_neg (1 / 2 : ℝ)
    have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
    have p1 := Real.exp_pos (1 / 2 : ℝ)
    have h3 : Real.exp (1 / 2) ≤ 2 := by nlinarith
    have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    rw [h4]; nlinarith
  have mj : ∀ z ∈ Metric.ball (0:ℂ) ρ, Maj M ok g (En M U (y₀ + z • e)) (Zb * er (Real.exp 1)) c.r₀ r₁ (max c.Ccl 0) (c.ccl / 2) := fun z hz => by
    have l := ln z hz
    refine maj_line hM hk hc h1 h2 p hN md hy₀ (by linarith) hA hT hZ mK (hw _ l) up low he ?_ (by linarith)
    exact (mul_le_mul_of_nonneg_right l.le (by positivity)).trans t1
  have tr : (Zb * er (Real.exp 1)).toReal ≤ 4 * Zb.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]; exact mul_le_mul_of_nonneg_right e3' Zp.le
  have Zt' : Zb * er (Real.exp 1) ≠ ⊤ := ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top
  have B0 : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖FH.C.Zper M g U (y₀ + z • e)‖ ≤ 4 * Zb.toReal := fun z hz => by
    have k := (enorm_integral_le_lintegral_enorm _).trans ((mj z hz).nil hk hM.balg.k0)
    have k := ENNReal.toReal_mono Zt' k
    rw [toReal_enorm] at k; exact k.trans tr
  have B1 : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖Zrep U F (y₀ + z • e) - FH.C.Zper M g U (y₀ + z • e)‖ ≤ 4 * η * Zb.toReal := fun z hz => by
    have k := sum_le' hM hk hc h1 h2 p hN md (nl z hz).le hr κ1 (by linarith [hc.c0.2]) (mj z hz)
    have k := ENNReal.toReal_mono (ENNReal.mul_ne_top Zt' ENNReal.ofReal_ne_top) k
    rw [ENNReal.toReal_add Zt' enorm_ne_top, eη, ENNReal.toReal_mul (a := Zb * er (Real.exp 1)), ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 + η), toReal_enorm] at k
    have := mul_le_mul_of_nonneg_right tr η0
    linarith
  have h0 : DifferentiableOn ℂ (fun z : ℂ => FH.C.Zper M g U (y₀ + z • e)) (Metric.ball 0 ρ) := by
    let W : M.Hist → ℝ := fun ω => Real.exp (3 * V) * (‖M.w y₀ ω‖ * Real.exp (K ω))
    have dl : Differentiable ℂ fun z : ℂ => y₀ + z • e := (differentiable_const _).add (differentiable_id.smul_const e)
    refine hol1 (b := W) (fun z hz => ?_) (Filter.Eventually.of_forall fun ω => ?_) (Filter.Eventually.of_forall fun ω z hz => ?_) ?_
    · obtain ⟨⟨K2, hE⟩, -⟩ := FH.PF.CN.abs_pre hM hc h1 h2 p hN md (nl z hz).le
      exact (hE.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · refine (wd ω).differentiableOn.mul (DifferentiableOn.cexp ?_)
      exact (tot_hol hc h1 h2 p.pot p.c17 hN ω ∅).comp dl.differentiableOn fun z hz => by simpa using nl z hz
    · have l := ln z hz
      rw [norm_mul, Complex.norm_exp]
      have a := hw _ l ω
      have b := (Complex.re_le_norm _).trans (FH.PF.CN.tot_bd hc h1 h2 p.c17 p.pot hN (nl z hz).le ω ∅)
      have q : ‖(y₀ + z • e) - y₀‖ * (10 * K ω + 2 * V) ≤ K ω + 2 * V := by
        have k0 := K0 ω
        have : ‖(y₀ + z • e) - y₀‖ ≤ 1 / 20 := by linarith
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 10 * K ω + 2 * V)
        linarith
      calc _ ≤ (‖M.w y₀ ω‖ * Real.exp (K ω + 2 * V)) * Real.exp V := mul_le_mul (a.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 q) (norm_nonneg _))) (Real.exp_le_exp.2 b) (Real.exp_pos _).le (by positivity)
        _ = W ω := by simp only [W]; rw [show 3 * V = 2 * V + V by ring, Real.exp_add, Real.exp_add]; ring
    · refine Integrable.const_mul ⟨((md.wm y₀).norm.mul (Real.measurable_exp.comp mK)).aestronglyMeasurable, ?_⟩ _
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) ((up ∅).trans_lt ENNReal.ofReal_lt_top)
      dsimp only
      rw [enorm_mul, enorm_norm]; congr 1
      rw [← ofReal_norm]; exact congrArg ENNReal.ofReal (Real.norm_of_nonneg (Real.exp_pos _).le)
  obtain ⟨q1, q2⟩ := log_compare hρ Zp (by norm_num : (0:ℝ) ≤ 4) η0 hη2 h0 hR r0 r1 eF B0 B1 val
  refine ⟨?_, Zn, Zt, val, q1.trans (le_of_eq (by ring)), q2.trans (le_of_eq (by ring))⟩
  have := (abs_le.1 val).1; nlinarith
end S
#print axioms compare_line
end FH.TR9
