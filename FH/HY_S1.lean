/-
FH.HY_S1: **the argument of Theorem C.12(c) and Theorem H.1 on the abstract path model** (`S1_abs`): from the comparison (C25) at field 0 (`Maj`, only for the mark lists that occur), a moment of the number of moves,
`|w_{ih}| ≤ e^{2h²K}` and (C23) with n = 2, the sum (C5) at the imaginary field `ih` is at most `Z^Φ_per exp(ε₂h²V/2 + 2h²S + b)`; and `|Zrep(0) - Z^Φ_per| ≤ Z^Φ_per(e^b - 1)`. Steps: Hölder (`holder_maj`), reality of the potential
(`conj_tot`), sum over the lists (`top_gen`). `idR`: identity theorem from the real points. No axioms, no `sorry`.
-/
import FH.HY_Top
import FH.PF_E2
import FH.CN_PC11e
open MeasureTheory FH.C FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.HY
open FH.C FH.R6 FH.PF FH.PB Classical
/-! ## one complex variable -/
/-- two holomorphic functions on a disc that agree at the real points agree -/
theorem idR {f g : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hg : DifferentiableOn ℂ g (Metric.ball 0 δ)) (h : ∀ x : ℝ, |x| < δ → f x = g x) : Set.EqOn f g (Metric.ball 0 δ) := by
  have o : IsOpen (Metric.ball (0:ℂ) δ) := Metric.isOpen_ball
  refine (hf.analyticOnNhd o).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd o) (convex_ball _ _).isPreconnected (Metric.mem_ball_self hδ) ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hV, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨e, he, hV⟩ := Metric.mem_nhds_iff.1 hV
  have p : 0 < min e δ / 2 := by have := lt_min he hδ; linarith
  have a : ‖((min e δ / 2 : ℝ) : ℂ)‖ = min e δ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg p.le]
  refine ⟨((min e δ / 2 : ℝ) : ℂ), hU ⟨hV ?_, ?_⟩, h _ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, a]; linarith [min_le_left e δ]
  · exact fun q => p.ne' (by exact_mod_cast (show ((min e δ / 2 : ℝ) : ℂ) = 0 from q))
  · rw [abs_of_pos p]; linarith [min_le_right e δ]
/-- a holomorphic function which is real at the real points -/
theorem conj_sym {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (h : ∀ x : ℝ, |x| < δ → (f x).im = 0) {z : ℂ} (hz : ‖z‖ < δ) : f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  have hg : DifferentiableOn ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (Metric.ball 0 δ) := fun w hw => by
    have w' : starRingEnd ℂ w ∈ Metric.ball (0:ℂ) δ := by simpa using hw
    have d := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds w')).hasDerivAt
    have t := hasDerivAt_iff_tendsto_slope.1 d
    have inj : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin w {w}ᶜ) (nhdsWithin (starRingEnd ℂ w) {starRingEnd ℂ w}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_conj.tendsto w).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun e => hz (star_injective e)
    have t2 := (Complex.continuous_conj.tendsto _).comp (t.comp inj)
    have hd : HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ (deriv f (starRingEnd ℂ w))) w := by
      refine hasDerivAt_iff_tendsto_slope.2 (t2.congr fun z => ?_)
      simp [slope_def_field]
    exact hd.differentiableAt.differentiableWithinAt
  have := idR hδ hf hg (fun x hx => by
    show f x = starRingEnd ℂ (f (starRingEnd ℂ (x:ℂ)))
    rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.2 (h x hx)]) (show starRingEnd ℂ z ∈ Metric.ball (0:ℂ) δ by simpa using hz)
  simpa using this
/-- the skew field alone -/
def e3 (s : ℂ) : Fld := ![0, 0, 0, s]
lemma e3_norm (s : ℂ) : ‖e3 s‖ = ‖s‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) (norm_le_pi_norm (e3 s) 3)
  fin_cases i <;> simp [e3]
lemma e3_smul (s : ℂ) : e3 s = s • e3 1 := by funext i; fin_cases i <;> simp [e3]
lemma e3_neg (s : ℂ) : e3 (-s) = -e3 s := by funext i; fin_cases i <;> simp [e3]
lemma e3_zero : e3 0 = 0 := by funext i; fin_cases i <;> simp [e3]
lemma e3_diff : Differentiable ℂ e3 := by
  have : e3 = fun s => s • e3 1 := funext e3_smul
  rw [this]; exact differentiable_id.smul_const _
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
/-! ## the potential at an imaginary field -/
/-- `Φ(-ih)` is the conjugate of `Φ(ih)` -/
theorem conj_tot (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (ω : M.Hist) (G : ML M) {h : ℝ} (hh : |h| < c.del R₀ j) :
    U.tot (-e3 (Complex.I * h)) ω G = starRingEnd ℂ (U.tot (e3 (Complex.I * h)) ω G) := by
  unfold Pot.tot
  rw [Complex.conj_tsum]
  refine tsum_congr fun a => ?_
  have dm := del_mon hc h1 (hp a).1
  have dp := del_pos hc h1 (U.gen a + 1)
  have df : DifferentiableOn ℂ (fun s => U.val a ω G (e3 s)) (Metric.ball 0 (c.del R₀ (U.gen a + 1))) := ((hp a).2.2.2.1 ω G).comp e3_diff.differentiableOn fun s hs => by
    simpa [e3_norm] using hs
  have := conj_sym dp df (fun x _ => by
    have := (hp a).2.2.2.2.1 ω G ![0, 0, 0, x]
    have e : (fun i => ((![0, 0, 0, x] i : ℝ) : ℂ) : Fld) = e3 x := by funext i; fin_cases i <;> simp [e3]
    rwa [e] at this) (z := Complex.I * h) (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith)
  rw [← e3_neg, ← this]; congr 2; simp
/-- `|Re Φ(ih) - Φ(0)| ≤ ε₂ h² V / 2` -/
theorem re_tot (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (hU : FH.C.C17 c R₀ j U) (hN : ∀ a, (U.sup a).Nonempty) (ω : M.Hist) (G : ML M) {h : ℝ} (hh : |h| ≤ c.del R₀ j / 2) :
    |(U.tot (e3 (Complex.I * h)) ω G).re - (U.tot 0 ω G).re| ≤ e2S c R₀ j * h ^ 2 * Fintype.card M.Cell / 2 := by
  have dp := del_pos hc h1 j
  have nh : ‖e3 (Complex.I * h)‖ = |h| := by rw [e3_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have k := C23_tot hc h1 hp hU hN ω G (y := 0) (h := e3 (Complex.I * h)) (by rw [norm_zero]; linarith) (by rw [nh]; exact hh)
  rw [zero_add, zero_sub, conj_tot hc h1 hp ω G (by linarith), nh, sq_abs] at k
  have e : U.tot (e3 (Complex.I * h)) ω G + starRingEnd ℂ (U.tot (e3 (Complex.I * h)) ω G) - 2 * U.tot 0 ω G = 2 * ((U.tot (e3 (Complex.I * h)) ω G).re - U.tot 0 ω G) := by rw [Complex.add_conj]; push_cast; ring
  rw [e, norm_mul, Complex.norm_ofNat] at k
  have r := Complex.abs_re_le_norm (((U.tot (e3 (Complex.I * h)) ω G).re : ℂ) - U.tot 0 ω G)
  rw [Complex.sub_re, Complex.ofReal_re] at r
  linarith
/-! ## Hölder -/
theorem holder_maj (hM : Mod6 M mG Ki ok g agree c C₅ R₀) {E₀ E : M.Hist → ML M → ℂ} {Zb : ℝ≥0∞} {r₀ r₁ Ct ct ϑ a S : ℝ} (hr : 0 ≤ r₀) (hT : Maj M ok g E₀ Zb r₀ r₁ Ct ct) (hct : 0 ≤ ct) (mE : ∀ G, Measurable fun ω => ‖E₀ ω G‖ₑ)
    {K : M.Hist → ℝ} (mK : Measurable K) (hK : ∀ G, (∃ X, ok X G) → ∫⁻ ω, ‖E₀ ω G‖ₑ * er (Real.exp (K ω)) ∂M.mu g G ≤ Zb * er (Real.exp S)) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1 / 2)
    (hE : ∀ ω G, ‖E ω G‖ₑ ≤ er (Real.exp a) * (‖E₀ ω G‖ₑ * er (Real.exp (ϑ * K ω)))) : Maj M ok g E (Zb * er (Real.exp (a + ϑ * S))) r₀ r₁ (max Ct 0) (ct / 2) := by
  intro G hG n x r h2 h3 hp sep
  haveI := hp
  let I : M.Hist → ℝ≥0∞ := fun ω => ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))
  have mI : Measurable I := Finset.measurable_prod _ fun i _ => by
    have : Measurable fun p : M.Hist × Tr M (M.nT g (r i)) => er (M.fail g p.2 p.1 G) := ENNReal.measurable_ofReal.comp ((failm hM _).comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))
    exact this.lintegral_prod_right'
  have I1 : ∀ ω, I ω ≤ 1 := fun ω => Finset.prod_le_one' fun i _ => by
    refine (lintegral_mono (g := fun _ => 1) fun s => ?_).trans (by simp)
    rcases FH.R6.fail01 (g := g) s ω G with h | h <;> rw [h] <;> simp
  have base := hT G hG n x r h2 h3 hp sep
  have mom := hK G hG
  set T : ℝ := Ct * M.kE G - ct * ∑ i, r i ^ (3 / 2 : ℝ) with hTd
  have pt : ∀ ω, ‖E₀ ω G‖ₑ * er (Real.exp (ϑ * K ω)) * I ω ≤ (‖E₀ ω G‖ₑ * I ω) ^ (1 - ϑ) * (‖E₀ ω G‖ₑ * er (Real.exp (K ω))) ^ ϑ := fun ω => by
    have q : (1 - ϑ) + ϑ = 1 := by ring
    have p1 : (0:ℝ) ≤ 1 - ϑ := by linarith
    rw [ENNReal.mul_rpow_of_nonneg _ _ p1, ENNReal.mul_rpow_of_nonneg _ _ h0]
    have e1 : ‖E₀ ω G‖ₑ = ‖E₀ ω G‖ₑ ^ (1 - ϑ) * ‖E₀ ω G‖ₑ ^ ϑ := by rw [← ENNReal.rpow_add_of_nonneg _ _ p1 h0, q, ENNReal.rpow_one]
    have e2 : er (Real.exp (K ω)) ^ ϑ = er (Real.exp (ϑ * K ω)) := by
      show ENNReal.ofReal _ ^ ϑ = ENNReal.ofReal _
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    have e3 : I ω ≤ I ω ^ (1 - ϑ) := by
      conv_lhs => rw [← ENNReal.rpow_one (I ω)]
      exact ENNReal.rpow_le_rpow_of_exponent_ge (I1 ω) (by linarith)
    calc _ = (‖E₀ ω G‖ₑ ^ (1 - ϑ) * ‖E₀ ω G‖ₑ ^ ϑ) * er (Real.exp (ϑ * K ω)) * I ω := by rw [← e1]
      _ ≤ (‖E₀ ω G‖ₑ ^ (1 - ϑ) * ‖E₀ ω G‖ₑ ^ ϑ) * er (Real.exp (ϑ * K ω)) * I ω ^ (1 - ϑ) := mul_le_mul_left' e3 _
      _ = _ := by rw [e2]; ring
  have hol : ∫⁻ ω, ‖E₀ ω G‖ₑ * er (Real.exp (ϑ * K ω)) * I ω ∂M.mu g G ≤ (Zb * er (Real.exp T)) ^ (1 - ϑ) * (Zb * er (Real.exp S)) ^ ϑ := by
    refine (lintegral_mono pt).trans ((ENNReal.lintegral_mul_norm_pow_le ((mE G).mul mI).aemeasurable ((mE G).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp mK))).aemeasurable (by linarith) h0 (by ring)).trans ?_)
    exact mul_le_mul' (ENNReal.rpow_le_rpow base (by linarith)) (ENNReal.rpow_le_rpow mom h0)
  have fin : (Zb * er (Real.exp T)) ^ (1 - ϑ) * (Zb * er (Real.exp S)) ^ ϑ = Zb * er (Real.exp ((1 - ϑ) * T + ϑ * S)) := by
    have p1 : (0:ℝ) ≤ 1 - ϑ := by linarith
    have ep : ∀ u v : ℝ, er (Real.exp u) ^ v = er (Real.exp (v * u)) := fun u v => by
      show ENNReal.ofReal _ ^ v = ENNReal.ofReal _
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    rw [ENNReal.mul_rpow_of_nonneg _ _ p1, ENNReal.mul_rpow_of_nonneg _ _ h0, ep, ep, Real.exp_add]
    have e1 : Zb = Zb ^ (1 - ϑ) * Zb ^ ϑ := by rw [← ENNReal.rpow_add_of_nonneg _ _ p1 h0, sub_add_cancel, ENNReal.rpow_one]
    rw [show er (Real.exp ((1 - ϑ) * T) * Real.exp (ϑ * S)) = er (Real.exp ((1 - ϑ) * T)) * er (Real.exp (ϑ * S)) from ENNReal.ofReal_mul (Real.exp_pos _).le]
    conv_rhs => rw [e1]
    ring
  rw [fin] at hol
  have s0 : 0 ≤ ∑ i, r i ^ (3 / 2 : ℝ) := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hr.trans (h2 i).1) _
  have k0 : (0:ℝ) ≤ M.kE G := Nat.cast_nonneg _
  calc ∫⁻ ω, ‖E ω G‖ₑ * I ω ∂M.mu g G ≤ ∫⁻ ω, er (Real.exp a) * (‖E₀ ω G‖ₑ * er (Real.exp (ϑ * K ω)) * I ω) ∂M.mu g G := lintegral_mono fun ω => by
        rw [← mul_assoc]; exact mul_le_mul_right' (hE ω G) _
    _ = er (Real.exp a) * ∫⁻ ω, ‖E₀ ω G‖ₑ * er (Real.exp (ϑ * K ω)) * I ω ∂M.mu g G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ er (Real.exp a) * (Zb * er (Real.exp ((1 - ϑ) * T + ϑ * S))) := mul_le_mul_left' hol _
    _ = Zb * er (Real.exp (a + ϑ * S) * Real.exp ((1 - ϑ) * T)) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
    _ ≤ Zb * er (Real.exp (a + ϑ * S) * Real.exp (max Ct 0 * M.kE G - ct / 2 * ∑ i, r i ^ (3 / 2 : ℝ))) := by
        refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)) _
        have a1 : (1 - ϑ) * (Ct * M.kE G) ≤ max Ct 0 * M.kE G := by
          have : (1 - ϑ) * Ct ≤ max Ct 0 := by
            rcases le_total Ct 0 with h | h
            · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans (le_max_right _ _)
            · exact (mul_le_of_le_one_left h (by linarith)).trans (le_max_left _ _)
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this k0
        have a2 : ct / 2 * ∑ i, r i ^ (3 / 2 : ℝ) ≤ (1 - ϑ) * (ct * ∑ i, r i ^ (3 / 2 : ℝ)) := by
          have := mul_nonneg hct s0; nlinarith
        rw [hTd]; linarith
    _ = _ := by rw [show er (Real.exp (a + ϑ * S) * Real.exp (max Ct 0 * M.kE G - ct / 2 * ∑ i, r i ^ (3 / 2 : ℝ))) = er (Real.exp (a + ϑ * S)) * er (Real.exp (max Ct 0 * M.kE G - ct / 2 * ∑ i, r i ^ (3 / 2 : ℝ))) from ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
/-! ## (S1) -/
/-- `Z^Φ_per(0)` as an extended number -/
def Z00 (M : PM) (g : ℝ) (U : Pot M) : ℝ≥0∞ := ∫⁻ ω, ‖M.w 0 ω * Complex.exp (U.tot 0 ω ∅)‖ₑ ∂M.mu g ∅
/-- (C25) at field zero for the mark lists that occur -/
def TopR (M : PM) (ok : Finset M.Cell → ML M → Prop) (g : ℝ) (U : Pot M) (r₀ r₁ Ct ct : ℝ) : Prop := Maj M ok g (fun ω G => M.w 0 ω * Complex.exp (U.tot 0 ω G)) (Z00 M g U) r₀ r₁ Ct ct
section S
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hk : OkC ok) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (p : FH.R6.CN.Pre5 mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys)
include hM hk hc h1 h2 p hN md
/-- one field, any majorant -/
theorem sum_le {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) {Zb : ℝ≥0∞} {Ct ct : ℝ} (hCt : Ct ≤ c.κ) (hct : c.c₀ ≤ ct) (hT : Maj M ok g (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) Zb c.r₀ (c.Rj R₀ (j - 1)) Ct ct) :
    Zb + ‖Zrep U F y - FH.C.Zper M g U y‖ₑ ≤ Zb * er (Real.exp (Fintype.card M.Cell * Real.exp (-(c.lam R₀ j * 2 ^ j)))) := by
  obtain ⟨⟨K, hE⟩, hS⟩ := FH.PF.CN.abs_pre hM hc h1 h2 p hN md hy
  have hr : ∀ a i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ c.Rj R₀ (j - 1) := fun a i => by
    obtain ⟨r1, r2⟩ := (p.lab a).2.2.2.2.2 i
    refine ⟨r1, r2.trans ?_⟩
    have ϱ := hc.r.2.2.1
    cases j with
    | zero => exact div_le_self (Rj0 hc h1 0).le (by linarith)
    | succ n => rw [Nat.add_sub_cancel, div_le_iff₀ (by linarith)]; unfold Cst.Rj; rw [pow_succ]; linarith
  have κ0 : 0 ≤ c.κ := by linarith [hc.k, le_max_right c.Ccl 0]
  have bb := bk_sum (lam0 hc h1 j) p.B (m₀ := 2 ^ j) (fun a => by exact_mod_cast (p.lab a).2.1) (fun a => (p.lab a).1.A0) fun a => (p.lab a).1.conn.1
  exact top_gen hM hk md.ev hT hE hS (by linarith [hc.pos.2.2.1]) hCt hct (fun a => TL.of5 κ0 (p.lab a).1 (hr a) hy) p.okm (by positivity) bb
/-- **(S1)**: `Z = Z^Φ_per(0)`; `V` = number of cells, `b = V e^{-λ_j W_j}` -/
theorem S1_abs (hT : TopR M ok g U c.r₀ (c.Rj R₀ (j - 1)) c.Ccl c.ccl) (hw0 : ∀ ω, M.w 0 ω = 1) {K : M.Hist → ℝ} (mK : Measurable K) {Cm : ℝ} (hK : ∀ G, ∫⁻ ω, er (Real.exp (K ω)) ∂M.mu g G ≤ er (Real.exp (Cm * Fintype.card M.Cell))) (hs : 1 ≤ M.mu g ∅ Set.univ)
    {h : ℝ} (hh : |h| ≤ c.del R₀ j / 2) (hh2 : h ^ 2 ≤ 1 / 4) (hw : ∀ ω, ‖M.w (e3 (Complex.I * h)) ω‖ ≤ Real.exp (2 * h ^ 2 * K ω)) :
    let V : ℝ := Fintype.card M.Cell
    let b := V * Real.exp (-(c.lam R₀ j * 2 ^ j))
    let Z : ℝ := (Z00 M g U).toReal
    0 < Z ∧ ‖Zrep U F 0 - Z‖ ≤ Z * (Real.exp b - 1) ∧ ‖Zrep U F (e3 (Complex.I * h))‖ ≤ Z * Real.exp (e2S c R₀ j * h ^ 2 * V / 2 + 2 * h ^ 2 * ((Cm + 2) * V) + b) := by
  intro V b Z
  have V0 : 0 ≤ V := Nat.cast_nonneg _
  have dp := del_pos hc h1 j
  have n0 : ‖(0:Fld)‖ ≤ c.del R₀ j := by rw [norm_zero]; exact dp.le
  have tb : ∀ ω G, |(U.tot 0 ω G).re| ≤ V := fun ω G => (Complex.abs_re_le_norm _).trans (tot_bd hc h1 h2 p.c17 p.pot hN n0 ω G)
  have en : ∀ ω G, ‖M.w 0 ω * Complex.exp (U.tot 0 ω G)‖ₑ = er (Real.exp (U.tot 0 ω G).re) := fun ω G => by rw [hw0, one_mul, ← ofReal_norm, Complex.norm_exp]
  have Zlow : er (Real.exp (-V)) ≤ Z00 M g U := by
    calc er (Real.exp (-V)) ≤ er (Real.exp (-V)) * M.mu g ∅ Set.univ := le_mul_of_one_le_right' hs
      _ = ∫⁻ ω, er (Real.exp (-V)) ∂M.mu g ∅ := (lintegral_const _).symm
      _ ≤ _ := lintegral_mono fun ω => by
        dsimp only; rw [en]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (tb ω ∅)).1]))
  have κ1 : max c.Ccl 0 ≤ c.κ := by linarith [hc.k]
  have T0 := sum_le hM hk hc h1 h2 p hN md n0 ((le_max_left _ _).trans κ1) (by linarith [hc.c0.1, hc.c0.2]) hT
  obtain ⟨⟨K0, hE0⟩, -⟩ := FH.PF.CN.abs_pre hM hc h1 h2 p hN md n0
  have mE : ∀ G, Measurable fun ω => ‖M.w 0 ω * Complex.exp (U.tot 0 ω G)‖ₑ := fun G => (hE0.meas.comp (measurable_id.prodMk measurable_const)).enorm
  have Zt : Z00 M g U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hE0.bd ∅)
  have ni : ‖e3 (Complex.I * h)‖ ≤ c.del R₀ j := by rw [e3_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
  have mom : ∀ G, (∃ X, ok X G) → ∫⁻ ω, ‖M.w 0 ω * Complex.exp (U.tot 0 ω G)‖ₑ * er (Real.exp (K ω)) ∂M.mu g G ≤ Z00 M g U * er (Real.exp ((Cm + 2) * V)) := fun G _ => by
    calc _ ≤ ∫⁻ ω, er (Real.exp V) * er (Real.exp (K ω)) ∂M.mu g G := lintegral_mono fun ω => by
          dsimp only; rw [en]; exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (tb ω G)).2)) _
      _ = er (Real.exp V) * ∫⁻ ω, er (Real.exp (K ω)) ∂M.mu g G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ er (Real.exp V) * er (Real.exp (Cm * V)) := mul_le_mul_left' (hK G) _
      _ = er (Real.exp (-V)) * er (Real.exp ((Cm + 2) * V)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_right' Zlow _
  have H := holder_maj hM (E := fun ω G => M.w (e3 (Complex.I * h)) ω * Complex.exp (U.tot (e3 (Complex.I * h)) ω G)) (a := e2S c R₀ j * h ^ 2 * V / 2) (by linarith [hc.pos.2.2.1]) hT (by linarith [hc.c0.1, hc.c0.2]) mE mK mom (ϑ := 2 * h ^ 2) (by positivity) (by linarith) fun ω G => by
    rw [en, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm, norm_mul, Complex.norm_exp]
    refine ENNReal.ofReal_le_ofReal ?_
    have q := (abs_le.1 (re_tot hc h1 p.pot p.c17 hN ω G hh)).2
    calc _ ≤ Real.exp (2 * h ^ 2 * K ω) * Real.exp (e2S c R₀ j * h ^ 2 * V / 2 + (U.tot 0 ω G).re) := mul_le_mul (hw ω) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  have T1 := sum_le hM hk hc h1 h2 p hN md ni κ1 (by linarith [hc.c0.2]) H
  have N1 := H.nil hk hM.balg.k0
  have z1 : ‖FH.C.Zper M g U (e3 (Complex.I * h))‖ₑ ≤ Z00 M g U * er (Real.exp (e2S c R₀ j * h ^ 2 * V / 2 + 2 * h ^ 2 * ((Cm + 2) * V))) := (enorm_integral_le_lintegral_enorm _).trans N1
  have z2 : ‖Zrep U F (e3 (Complex.I * h))‖ₑ ≤ Z00 M g U * er (Real.exp (e2S c R₀ j * h ^ 2 * V / 2 + 2 * h ^ 2 * ((Cm + 2) * V))) * er (Real.exp b) := by
    calc _ = ‖FH.C.Zper M g U (e3 (Complex.I * h)) + (Zrep U F (e3 (Complex.I * h)) - FH.C.Zper M g U (e3 (Complex.I * h)))‖ₑ := by rw [add_sub_cancel]
      _ ≤ _ := (enorm_add_le _ _).trans ((add_le_add_right z1 _).trans T1)
  have zp : FH.C.Zper M g U 0 = ((Z00 M g U).toReal : ℂ) := by
    let f : M.Hist → ℝ := fun ω => Real.exp (U.tot 0 ω ∅).re
    have ef : ∀ ω, M.w 0 ω * Complex.exp (U.tot 0 ω ∅) = (f ω : ℂ) := fun ω => by
      have im : (U.tot 0 ω ∅).im = 0 := by
        have s := (val_sum hc h1 p.c17 p.pot hN n0 ω ∅).of_norm
        show (∑' a, U.val a ω ∅ _).im = 0
        rw [Complex.im_tsum s]
        have : ∀ a, (U.val a ω ∅ 0).im = 0 := fun a => by
          have := (p.pot a).2.2.2.2.1 ω ∅ 0
          have e : (fun i => (((0 : Fin 4 → ℝ) i : ℝ) : ℂ) : Fld) = 0 := by funext i; simp
          rwa [e] at this
        simp only [this]; exact tsum_zero
      have t : U.tot 0 ω ∅ = (((U.tot 0 ω ∅).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using im)
      rw [hw0, one_mul]; conv_lhs => rw [t]
      rw [← Complex.ofReal_exp]
    have m1 : Measurable fun ω => M.w 0 ω * Complex.exp (U.tot 0 ω ∅) := hE0.meas.comp (measurable_id.prodMk measurable_const)
    unfold FH.C.Zper Z00
    simp only [ef] at m1 ⊢
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) (Complex.measurable_re.comp m1).aestronglyMeasurable]
    congr 2
    exact lintegral_congr fun ω => by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) Zlow)) Zt, ?_, ?_⟩
  · rw [← zp]
    have r2 := ENNReal.toReal_mono (ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top) T0
    rw [ENNReal.toReal_add Zt enorm_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, toReal_enorm] at r2
    show _ ≤ _ * (Real.exp b - 1)
    linarith
  · have r2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) z2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le, toReal_enorm] at r2
    rw [Real.exp_add]; linarith
end S
end FH.HY
#print axioms FH.HY.idR
#print axioms FH.HY.holder_maj
#print axioms FH.HY.S1_abs
