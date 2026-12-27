/-
FH.CN_G: copy of FH.R6_G for the corrected condition `LCrS` (FH.CN_Sep: marks separated from the flags) and the class `StartS`. The lower bound in C13 is used only for a realized exterior. No axioms, no `sorry`.
-/
import FH.R6_N
import FH.CN_C8
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
theorem ofR_mul3 {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : er (a * b * d) = er a * er b * er d := by unfold er; rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
theorem ofR_mul {a b : ℝ} (ha : 0 ≤ a) : er (a * b) = er a * er b := ENNReal.ofReal_mul ha
section one
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F)
  {a : M.Pt} {L : Label M g} (hL : Ok5 mG agree c.κ (c.del R₀ j) L) (hS : L.S ⊆ M.B a (c.Rj R₀ j / 20)) (hr : ∀ i, c.r₀ ≤ L.r i ∧ L.r i ≤ c.Rj R₀ j / c.K) (hlk : LokS ok L)
  {n : ℕ} {q : Tr M n} {i : Fin n} (hQ : TC M a (c.Rj R₀ j) (q.2 i))
include hM hc th st hL hQ in
theorem NI_le {gd : L.Θ₀ → Prop} (h3 : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G y, ‖y‖ ≤ c.del R₀ j → ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ))) * L.ind ω G s)
    {θ : L.Θ} (hθ : Gd L gd θ) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) :
    er ‖NI U L y q i θ ω‖ ≤ E0 U (q.2 i) (L.marks θ.1) ω * er (Real.exp (tt C₅ y * Ki (q.2 i) ω)) * er (Real.exp (et c C₅ (c.Rj R₀ j) y)) * er (L.A * Real.exp (-(c.κ * M.kE (L.marks θ.1)))) * er (L.ind ω (L.marks θ.1) θ.2) := by
  have b1 := wt_norm hM hc th st hQ hy ω (L.marks θ.1)
  have b2 := h3 θ.1 hθ.1 θ.2 hθ.2 ω (L.marks θ.1) y (hy.trans (del_mon hc th.h1 (Nat.le_succ j)))
  have b3 := prodI (g := g) n q i ω (L.marks θ.1)
  have A0 := hL.A0
  unfold NI
  rw [norm_mul, norm_mul]
  calc _ ≤ er (‖M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1))‖ * (L.A * Real.exp (-(c.κ * M.kE (L.marks θ.1))) * L.ind ω (L.marks θ.1) θ.2)) := by
        refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_of_le_one_right (by positivity) b3) ?_)
        gcongr
    _ = er ‖M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1))‖ * er (L.A * Real.exp (-(c.κ * M.kE (L.marks θ.1)))) * er (L.ind ω (L.marks θ.1) θ.2) := by
        rw [ofR_mul (norm_nonneg _), ofR_mul (by positivity)]; ring
    _ ≤ _ := by gcongr
include hc th in
/-- the exponent -/
theorem expo {k sg : ℝ} (hk0 : 0 ≤ k) (h0 : 0 ≤ sg) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) :
    (1 - tt C₅ y) * (c.Ccl * k - c.ccl * sg) + tt C₅ y * (Csh c * (8 * c.Rj R₀ j ^ 3)) + et c C₅ (c.Rj R₀ j) y + -(c.κ * k) ≤ 1 / 3 + -(c.c₀ * sg) := by
  obtain ⟨n1, n2, n3⟩ := nums hc th hy
  have t0 := tt0 (C₅ := C₅) y
  have a1 : (1 - tt C₅ y) * (c.Ccl * k) ≤ c.κ * k := by
    have h1 : (1 - tt C₅ y) * c.Ccl ≤ max c.Ccl 0 := by
      have := le_max_left c.Ccl 0; have := le_max_right c.Ccl 0
      calc _ ≤ (1 - tt C₅ y) * max c.Ccl 0 := by gcongr; linarith
        _ ≤ 1 * max c.Ccl 0 := by gcongr; linarith
        _ = _ := one_mul _
    have := hc.k
    calc _ = ((1 - tt C₅ y) * c.Ccl) * k := by ring
      _ ≤ _ := by gcongr; linarith
  have a2 : c.c₀ * sg ≤ (1 - tt C₅ y) * (c.ccl * sg) := by
    have := hc.c0
    have h1 : c.c₀ ≤ (1 - tt C₅ y) * c.ccl := by nlinarith
    calc _ ≤ ((1 - tt C₅ y) * c.ccl) * sg := by gcongr
      _ = _ := by ring
  nlinarith
include hM hc th hk st hL hS hr hlk hQ
set_option maxHeartbeats 1000000 in
/-- for a good `θ₀`: the integral over the samples and the histories -/
theorem N_inner {gd : L.Θ₀ → Prop} (h3 : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G y, ‖y‖ ≤ c.del R₀ j → ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ))) * L.ind ω G s)
    {e : M.Ext} (ha : M.adm g (q.2 i) e) (hp : M.plain (q.2 i) e) (hreal : Realized M (q.2 i) e) {θ₀ : L.Θ₀} (hθ : gd θ₀) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) :
    ∫⁻ s, ∫⁻ ω, er ‖NI U L y q i (θ₀, s) ω‖ ∂M.ker g (q.2 i) (L.marks θ₀) e ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ≤ D0 g U (q.2 i) e * er (3 / 2 * L.book c.c₀) := by
  haveI := fun i => (hL.tri i).1
  haveI := hM.mx.kfin (q.2 i) (L.marks θ₀) e
  set G := L.marks θ₀
  have A0 := hL.A0
  have gds : ∀ᵐ s ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))), ∀ i, TCl (L.x i) (L.r i) (s i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) i).ae (hL.tri i).2
  by_cases hz : ∃ ω s y', L.f ω G θ₀ s y' ≠ 0
  swap
  · push_neg at hz
    have : ∀ s ω, er ‖NI U L y q i (θ₀, s) ω‖ = 0 := fun s ω => by
      unfold NI; dsimp only; rw [hz ω s y]; simp [er]
    simp [this]
  obtain ⟨ω', s', y', hz⟩ := hz
  have sub : L.S ⊆ M.cells (q.2 i) := fun z hz => (hQ.deep z (hS hz)).1
  have oG : ok (M.cells (q.2 i)) G := hk.mono _ _ _ sub (hlk.1 _ _ _ _ _ hz)
  let Eω : M.Hist → ℝ≥0∞ := fun ω => E0 U (q.2 i) G ω * er (Real.exp (tt C₅ y * Ki (q.2 i) ω))
  let K0 : ℝ≥0∞ := er (Real.exp (et c C₅ (c.Rj R₀ j) y)) * er (L.A * Real.exp (-(c.κ * M.kE G)))
  have mE : Measurable Eω := (E0m hM st G).mul (Real.measurable_exp.comp ((Km hM).const_mul _)).ennreal_ofReal
  have mi : Measurable fun p : L.Smp × M.Hist => er (L.ind p.2 G p.1) := by
    refine (Finset.measurable_prod _ fun l _ => ?_).ennreal_ofReal
    have m : Measurable fun p : L.Smp × M.Hist => (p.1 l, p.2, G) := ((measurable_pi_apply l).comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
    exact (failm hM _).comp m
  have K0t : K0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have rpos : ∀ i, 0 ≤ L.r i := fun i => by linarith [(hr i).1, hc.pos.2.2.1]
  have fs0 : 0 ≤ ∑ i, L.r i ^ (3 / 2 : ℝ) := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (rpos i) _
  have rK : ∀ l, L.r l ≤ M.side (q.2 i) / c.K := fun l => (hr l).2.trans (div_le_div_of_nonneg_right hQ.s1 (by linarith [hc.K1]))
  have c14 := C14 hM hc th st hQ ha hp hreal (x := L.x) (r := L.r) oG (fun z hz => hQ.deep _ (hS (hL.inside θ₀ z hz))) (fun l => ⟨(hr l).1, (hr l).2.trans (div_le_div_of_nonneg_right hQ.s1 (by linarith [hc.K1]))⟩)
    (fun l z hz => hQ.deep _ (hS (hL.res l hz))) hL.dis (hlk.2 _ _ _ _ _ hz) (fun l => (hL.tri l).1) (fun l => fail_int hM _ _ _ (hL.tri l).1 G) (tt0 (C₅ := C₅) y) ((nums hc th hy).1.trans (by norm_num))
  calc _ ≤ ∫⁻ s, ∫⁻ ω, K0 * (Eω ω * er (L.ind ω G s)) ∂M.ker g (q.2 i) G e ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) :=
        lintegral_mono_ae (gds.mono fun s hs => lintegral_mono fun ω => (NI_le hM hc th st hL hQ h3 (θ := (θ₀, s)) ⟨hθ, hs⟩ hy ω).trans (le_of_eq (by simp only [Eω, K0]; ring)))
    _ = K0 * ∫⁻ s, ∫⁻ ω, Eω ω * er (L.ind ω G s) ∂M.ker g (q.2 i) G e ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) := by
        rw [← lintegral_const_mul' _ _ K0t]; exact lintegral_congr fun s => lintegral_const_mul' _ _ K0t
    _ = K0 * ∫⁻ ω, ∫⁻ s, Eω ω * er (L.ind ω G s) ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ∂M.ker g (q.2 i) G e := by
        rw [lintegral_lintegral_swap ((mE.comp measurable_snd).mul mi).aemeasurable]
    _ = K0 * ∫⁻ ω, E0 U (q.2 i) G ω * (∏ l, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (L.x l) (L.r l) (M.nT g (L.r l))) * er (Real.exp (tt C₅ y * Ki (q.2 i) ω)) ∂M.ker g (q.2 i) G e := by
        congr 1; refine lintegral_congr fun ω => ?_
        have mi' : Measurable fun s : L.Smp => er (L.ind ω G s) := mi.comp (measurable_id.prodMk (measurable_const (a := ω)))
        rw [lintegral_const_mul _ mi', ind_int hM L (fun l => (hL.tri l).1)]
        simp only [Eω]; ring
    _ ≤ K0 * (D0 g U (q.2 i) e * er (Real.exp ((1 - tt C₅ y) * (c.Ccl * M.kE G - c.ccl * ∑ i, L.r i ^ (3 / 2 : ℝ)) + tt C₅ y * (Csh c * (8 * c.Rj R₀ j ^ 3))))) := mul_le_mul_left' c14 _
    _ = D0 g U (q.2 i) e * er (L.A * Real.exp ((1 - tt C₅ y) * (c.Ccl * M.kE G - c.ccl * ∑ i, L.r i ^ (3 / 2 : ℝ)) + tt C₅ y * (Csh c * (8 * c.Rj R₀ j ^ 3)) + et c C₅ (c.Rj R₀ j) y + -(c.κ * M.kE G))) := by
        simp only [K0]
        rw [Real.exp_add _ (-(c.κ * M.kE G)), Real.exp_add _ (et c C₅ (c.Rj R₀ j) y), ofR_mul A0, ofR_mul A0, ofR_mul (by positivity), ofR_mul (by positivity)]; ring
    _ ≤ _ := by
        refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _
        calc _ ≤ L.A * Real.exp (1 / 3 + -(c.c₀ * ∑ i, L.r i ^ (3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (expo hc th (Nat.cast_nonneg _) fs0 hy)) A0
          _ = Real.exp (1 / 3) * (L.A * Real.exp (-(c.c₀ * ∑ i, L.r i ^ (3 / 2 : ℝ)))) := by rw [Real.exp_add]; ring
          _ ≤ 3 / 2 * (L.A * Real.exp (-(c.c₀ * ∑ i, L.r i ^ (3 / 2 : ℝ)))) := by gcongr; exact e13
/-- **second estimate of C.8**: `|N| ≤ (3/2) b_A D_0` -/
theorem N_le {e : M.Ext} (ha : M.adm g (q.2 i) e) (hp : M.plain (q.2 i) e) (hreal : Realized M (q.2 i) e) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) : ‖Nint U L y q i e‖ ≤ 3 / 2 * L.book c.c₀ * (D0 g U (q.2 i) e).toReal := by
  obtain ⟨gd, h1, h2, h3⟩ := hL.gd
  obtain ⟨h, mh, eh⟩ := h2 y
  haveI := hL.prob
  haveI := fun i => (hL.tri i).1
  have b0 : 0 ≤ L.book c.c₀ := mul_nonneg hL.A0 (Real.exp_pos _).le
  have h3' : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G y, ‖y‖ ≤ c.del R₀ j → ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ))) * L.ind ω G s := fun θ h s hs => (h3 θ h s hs).2.1
  have D0t := D0top hM hc th st hQ ha hp
  rw [Nint_eq hM st.pot hL h1 eh]
  have key : ∫⁻ θ, ∫⁻ ω, er ‖NIh U L h y q i θ ω‖ ∂M.ker g (q.2 i) (L.marks θ.1) e ∂L.π ≤ D0 g U (q.2 i) e * er (3 / 2 * L.book c.c₀) := by
    have mm : Measurable fun θ : L.Θ => ∫⁻ ω, er ‖NIh U L h y q i θ ω‖ ∂M.ker g (q.2 i) (L.marks θ.1) e := by
      have := meas_lint (kerm hM st.pot hL n i) (fun _ => hM.mx.kfin _ _ _) (f := fun p ω => er ‖NIh U L h y p.1.1 i p.2 ω‖) (NIm hM st.pot hL mh y i).norm.ennreal_ofReal
      exact this.comp ((measurable_const (a := (q, e))).prodMk measurable_id)
    have e1 : ∀ᵐ θ₀ ∂L.π₀, ∫⁻ s, ∫⁻ ω, er ‖NIh U L h y q i (θ₀, s) ω‖ ∂M.ker g (q.2 i) (L.marks θ₀) e ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ≤ D0 g U (q.2 i) e * er (3 / 2 * L.book c.c₀) := h1.mono fun θ₀ hθ => by
      refine le_trans (le_of_eq ?_) (N_inner hM hc th hk st hL hS hr hlk hQ h3' ha hp hreal hθ hy)
      have gds : ∀ᵐ s ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))), ∀ i, TCl (L.x i) (L.r i) (s i) := ae_all_iff.2 fun i =>
        (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) i).ae (hL.tri i).2
      refine lintegral_congr_ae (gds.mono fun s hs => lintegral_congr fun ω => ?_)
      unfold NIh NI; dsimp only; rw [eh θ₀ hθ s hs]
    unfold Label.π
    rw [lintegral_prod _ mm.aemeasurable]
    refine (lintegral_mono_ae e1).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have fin : D0 g U (q.2 i) e * er (3 / 2 * L.book c.c₀) ≠ ⊤ := ENNReal.mul_ne_top D0t ENNReal.ofReal_ne_top
  have l1 : er ‖∫ θ, ∫ ω, NIh U L h y q i θ ω ∂M.ker g (q.2 i) (L.marks θ.1) e ∂L.π‖ ≤ D0 g U (q.2 i) e * er (3 / 2 * L.book c.c₀) := by
    refine le_trans ?_ key
    rw [er, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun θ => ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun ω => ?_))
    rw [er, ofReal_norm]
  have := (ENNReal.ofReal_le_iff_le_toReal fin).1 l1
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, show (er (3 / 2 * L.book c.c₀)).toReal = 3 / 2 * L.book c.c₀ from ENNReal.toReal_ofReal (by positivity), mul_comm]
/-- **(C16)**: the denominator is not zero, `|G_{A,i}| ≤ 3 b_A` -/
theorem NDle {e : M.Ext} (ha : M.adm g (q.2 i) e) (hp : M.plain (q.2 i) e) (hreal : Realized M (q.2 i) e) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) : Dint (g := g) U y (q.2 i) e ≠ 0 ∧ ‖Nint U L y q i e / Dint (g := g) U y (q.2 i) e‖ ≤ 3 * L.book c.c₀ :=
  C_16 (ENNReal.toReal_pos (D0pos hM hc th st hQ ha hp hreal) (D0top hM hc th st hQ ha hp)) (D_ratio hM hc th st hQ ha hp hreal hk hy) (N_le hM hc th hk st hL hS hr hlk hQ ha hp hreal hy) (mul_nonneg hL.A0 (Real.exp_pos _).le)
omit hr in
/-- `N` is holomorphic in the fields -/
theorem N_hol {e : M.Ext} (ha : M.adm g (q.2 i) e) (hp : M.plain (q.2 i) e) : DifferentiableOn ℂ (fun y => Nint U L y q i e) (Metric.ball 0 (c.del R₀ (j + 1))) := by
  obtain ⟨gd, h1, h2, h3⟩ := hL.gd
  haveI := pi_prob hL
  have KKt := KKtop hM hc th st hQ ha hp
  have dj := del_mon hc th.h1 (Nat.le_succ j)
  have A0 := hL.A0
  let B : ℝ := Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3) * Real.exp (1 / 3) * L.A
  have B0 : 0 ≤ B := by positivity
  have bd : ∀ θ, Gd L gd θ → ∀ y ∈ Metric.ball (0:Fld) (c.del R₀ (j + 1)), ∀ ω, ‖NI U L y q i θ ω‖ ≤ B * Real.exp (Ki (q.2 i) ω) := fun θ hθ y hy ω => by
    have hy := (mem_ball_zero_iff.1 hy).le
    obtain ⟨n1, n2, n3⟩ := nums hc th hy
    have k0 : (0:ℝ) ≤ Ki (q.2 i) ω := Nat.cast_nonneg _
    have t0 := tt0 (C₅ := C₅) y
    have csh0 : 0 ≤ Csh c := by have := hc.pos.1; have := hc.pos.2.1; have := hc.v; unfold Csh; linarith
    have R0 := Rj0 hc th.h1 j
    have h := NI_le hM hc th st hL hQ (fun θ h s hs => (h3 θ h s hs).2.1) hθ hy ω
    have h' : er ‖NI U L y q i θ ω‖ ≤ er (B * Real.exp (Ki (q.2 i) ω)) := by
      refine h.trans ?_
      calc _ ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * er (Real.exp (Ki (q.2 i) ω)) * er (Real.exp (1 / 3)) * er L.A * er 1 := by
            gcongr
            · exact E0_le hM hc th st hQ ω _
            · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
            · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans (le_add_of_nonneg_left (by positivity)) n3))
            · refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right A0 (Real.exp_le_one_iff.2 ?_))
              have : 0 ≤ c.κ := by have := hc.k; have := le_max_right c.Ccl 0; linarith
              rw [neg_nonpos]; positivity
            · exact ENNReal.ofReal_le_ofReal (ind01 L ω _ _).2
        _ = _ := by
            simp only [B]
            rw [ofR_mul (by positivity), ofR_mul (by positivity), ofR_mul (by positivity)]; simp only [er, ENNReal.ofReal_one]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'
  have iK : ∀ G, (G = ∅ ∨ ok (M.cells (q.2 i)) G) → (∀ z ∈ G, M.mcell z ∈ M.cells (q.2 i) ∧ M.side (q.2 i) / 6 ≤ M.depth (q.2 i) (M.mcell z)) → Integrable (fun ω => B * Real.exp (Ki (q.2 i) ω)) (M.ker g (q.2 i) G e) ∧ ∫ ω, B * Real.exp (Ki (q.2 i) ω) ∂M.ker g (q.2 i) G e ≤ B * (KK c g (q.2 i) e).toReal := fun G oG m1 => by
    have m : Measurable fun ω => Real.exp (Ki (q.2 i) ω : ℝ) := Real.measurable_exp.comp (Km hM)
    have l := intK hM hc th st hQ ha hp G oG m1
    have i1 : Integrable (fun ω => Real.exp (Ki (q.2 i) ω : ℝ)) (M.ker g (q.2 i) G e) := ⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 (l.trans_lt (lt_top_iff_ne_top.2 KKt))⟩
    refine ⟨i1.const_mul B, ?_⟩
    rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) m.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono KKt l) B0
  have NIeq : ∀ y h, (∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, L.f ω G θ s y = h ((ω, G), (θ, s))) → ∀ θ, Gd L gd θ → NI U L y q i θ = NIh U L h y q i θ := fun y h eh θ hθ => by
    funext ω; unfold NI NIh; rw [eh θ.1 hθ.1 θ.2 hθ.2]
  have mk1 : ∀ θ : L.Θ, ∀ z ∈ L.marks θ.1, M.mcell z ∈ M.cells (q.2 i) ∧ M.side (q.2 i) / 6 ≤ M.depth (q.2 i) (M.mcell z) := fun θ z hz => hQ.deep _ (hS (hL.inside θ.1 z hz))
  have sub : L.S ⊆ M.cells (q.2 i) := fun z hz => (hQ.deep z (hS hz)).1
  have zz : ∀ θ : L.Θ, (∀ ω y, NI U L y q i θ ω = 0) ∨ ok (M.cells (q.2 i)) (L.marks θ.1) := fun θ => by
    by_cases hz : ∃ ω y', L.f ω (L.marks θ.1) θ.1 θ.2 y' ≠ 0
    · obtain ⟨ω', y', hz⟩ := hz; exact .inr (hk.mono _ _ _ sub (hlk.1 _ _ _ _ _ hz))
    · push_neg at hz; exact .inl fun ω y => by unfold NI; rw [hz ω y]; simp
  refine hol_int (F := fun y θ => ∫ ω, NI U L y q i θ ω ∂M.ker g (q.2 i) (L.marks θ.1) e) (b := fun _ => B * (KK c g (q.2 i) e).toReal) (fun y hy => ?_) ((Gd_ae hL h1).mono fun θ hθ => ?_) ((Gd_ae hL h1).mono fun θ hθ y hy => ?_) (integrable_const _)
  · obtain ⟨h, mh, eh⟩ := h2 y
    have m := (NIm2 hM st.pot hL mh y i).comp ((measurable_const (a := (q, e))).prodMk (measurable_id (α := L.Θ)))
    exact m.aestronglyMeasurable.congr ((Gd_ae hL h1).mono fun θ hθ => by show ∫ ω, NIh U L h y q i θ ω ∂_ = ∫ ω, NI U L y q i θ ω ∂_; rw [NIeq y h eh θ hθ]; rfl)
  · rcases zz θ with h0 | oG
    · simp only [h0]; exact differentiableOn_const _
    refine hol_int (b := fun ω => B * Real.exp (Ki (q.2 i) ω)) (fun y hy => ?_) (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω y hy => bd θ hθ y hy ω) (iK _ (.inr oG) (mk1 θ)).1
    · obtain ⟨h, mh, eh⟩ := h2 y
      rw [NIeq y h eh θ hθ]
      exact ((NIm hM st.pot hL mh y i).comp ((measurable_const (a := ((q, e), θ))).prodMk (measurable_id (α := M.Hist)))).aestronglyMeasurable
    · unfold NI
      refine ((((hM.den.winz _ ω).mono (Metric.ball_subset_ball (del8 hc th.h1 _))).mul ((on_hol hc th.h1 th.h2 st.c17 st.pot _ ω _).mono (Metric.ball_subset_ball dj)).cexp).mul (((h3 θ.1 hθ.1 θ.2 hθ.2).2.2.1 _ _).mono (Metric.ball_subset_ball dj))).mul (differentiableOn_const _)
  · rcases zz θ with h0 | oG
    · simp only [h0, integral_zero, norm_zero]; exact mul_nonneg B0 ENNReal.toReal_nonneg
    · exact (norm_integral_le_of_norm_le (iK _ (.inr oG) (mk1 θ)).1 (ae_of_all _ fun ω => bd θ hθ y hy ω)).trans (iK _ (.inr oG) (mk1 θ)).2
omit hk hS hr hlk hL in
theorem D_hol {e : M.Ext} (ha : M.adm g (q.2 i) e) (hp : M.plain (q.2 i) e) : DifferentiableOn ℂ (fun y => Dint (g := g) U y (q.2 i) e) (Metric.ball 0 (c.del R₀ (j + 1))) := by
  have KKt := KKtop hM hc th st hQ ha hp
  have dj := del_mon hc th.h1 (Nat.le_succ j)
  let B : ℝ := Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3) * Real.exp (1 / 3)
  have m : Measurable fun ω => Real.exp (Ki (q.2 i) ω : ℝ) := Real.measurable_exp.comp (Km hM)
  have i0 : Integrable (fun ω => Real.exp (Ki (q.2 i) ω : ℝ)) (M.ker g (q.2 i) ∅ e) :=
    ⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 ((intK hM hc th st hQ ha hp ∅ (.inl rfl) fun z hz => absurd hz (Finset.notMem_empty z)).trans_lt (lt_top_iff_ne_top.2 KKt))⟩
  have i1 := i0.const_mul B
  refine hol_int (F := fun y ω => M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω ∅)) (b := fun ω => B * Real.exp (Ki (q.2 i) ω)) (fun y hy => (wum hM st y ∅).aestronglyMeasurable) (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω y hy => ?_) i1
  · exact ((hM.den.winz _ ω).mono (Metric.ball_subset_ball (del8 hc th.h1 _))).mul ((on_hol hc th.h1 th.h2 st.c17 st.pot _ ω _).mono (Metric.ball_subset_ball dj)).cexp
  · have hy := (mem_ball_zero_iff.1 hy).le
    obtain ⟨n1, n2, n3⟩ := nums hc th hy
    have k0 : (0:ℝ) ≤ Ki (q.2 i) ω := Nat.cast_nonneg _
    have t0 := tt0 (C₅ := C₅) y
    have csh0 : 0 ≤ Csh c := by have := hc.pos.1; have := hc.pos.2.1; have := hc.v; unfold Csh; linarith
    have R0 := Rj0 hc th.h1 j
    have h := wt_norm hM hc th st hQ hy ω ∅
    have h' : er ‖M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω ∅)‖ ≤ er (B * Real.exp (Ki (q.2 i) ω)) := by
      refine h.trans ?_
      calc _ ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * er (Real.exp (Ki (q.2 i) ω)) * er (Real.exp (1 / 3)) := by
            gcongr
            · exact E0_le hM hc th st hQ ω _
            · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
            · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans (le_add_of_nonneg_left (by positivity)) n3))
        _ = _ := by
            simp only [B]
            rw [ofR_mul (by positivity), ofR_mul (by positivity)]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'
end one
end FH.R6.CN
#print axioms FH.R6.CN.NDle
#print axioms FH.R6.CN.N_hol
#print axioms FH.R6.CN.D_hol
