/-
FH.W19_Start. Input C.0 for the probed start family: `W14.Probe.StartP` (stated as INPUT in FH.W14_Probe) is PROVED, `startP`.
`room`: at `turn 1` the weight is EXACTLY the jet weight times exp(-(d_tot/8 + 3/4 T_f)). The slopes use d_tot/16 of it. One strength reads
one coordinate, so the sampled density is at most exp(3 lam), and it is 1 without a failed label. A failed label comes either with a letter
(degree at least 1) or, without letters, stays for the whole period, T_f >= J >= 1. So `l₀` depends on the slope bound B only.
-/
import FH.W14_Probe
import FH.R6_In5
import FH.CN_OutB
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W19
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W14.Probe

section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) {d J : ℕ} [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d

lemma deg_pos {s : FHG.Shape} (l : Lt s) : 1 ≤ l.deg := by
  rcases l with a | p | e | p | p | p | p | p <;> simp only [Lt.deg] <;> omega

omit [NeZero d] in
lemma fy_one (l : Lt (FHG.tor d)) : l.fy (turn 1) = 1 := by
  simp [turn, Lt.fy]

/-- the weight at `turn 1`, exactly -/
theorem room (hτ : 0 < D.τ) (ω : (𝐘).Ω) :
    ‖swF b ε P hor d J (turn 1) ω‖ * Real.exp ((dtot ω : ℝ) / 8 + 3 / 4 * Tfail (J * 1) ω) = jet (P.τ * P.μ) (J * 1) ω := by
  have h2 : (turn 1 : C.Fld) 2 = 0 := by simp [turn]
  have hd : Real.exp ((dtot ω : ℝ) / 8) = ∏ k, Real.exp (ysF * (ω.1.2.1 k).1.deg) := by
    rw [← Real.exp_sum]; congr 1
    unfold dtot ysF; push_cast
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by
      show (((ω.1.2.1 k).1.deg : ℕ) : ℝ) / 8 = _
      ring
  unfold swF jet
  rw [Real.exp_add, hd, norm_mul, mul_mul_mul_comm, norm_prod, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_mul, norm_sg, one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, fy_one, norm_one, mul_one]
    set l := (ω.1.2.1 k).1
    set z := sit b (FHG.tor d) (l.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1
    have n : ‖((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z‖ = D.τ * Real.exp (ysF * l.deg) * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    show _ = ‖(if l.skew then (0:ℂ) else ((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z)‖ + ‖(if l.skew then ((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z else (0:ℂ))‖
    split_ifs
    · rw [norm_zero, zero_add, n]; ring
    · rw [norm_zero, add_zero, n]; ring
  · unfold decay
    rw [h2, zero_mul, add_zero, ← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re, ← Real.exp_add]
    congr 1
    have i3 := stt_int b ε hor d ω (fun l => (𝐘).en l - P.τ * P.μ * b.q l) 0 J
    have i4 := stt_int b ε hor d ω (fun _ => 1) 0 J
    have e4 : Tfail (J * 1) ω = ∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun _ => (1:ℝ) := by
      unfold Tfail; rw [mul_one]
      refine intervalIntegral.integral_congr fun t _ => ?_
      show (((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℕ) : ℝ) = _
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      cases stt ω t x <;> simp
    have e1 : (∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l) =
        (∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (𝐘).en l - P.τ * P.μ * b.q l) + 3 / 4 * ∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun _ => (1:ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine Eq.trans ?_ (intervalIntegral.integral_add i3 (i4.const_mul (3 / 4)))
      refine intervalIntegral.integral_congr fun t _ => ?_
      show (∑ x, _) = (∑ x, _) + 3 / 4 * ∑ x, _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases stt ω t x with
      | none => simp
      | some l => simp only [Option.elim]; unfold ysF; ring
    rw [e1, e4, mul_one]
    refine Eq.trans ?_ (rfl : -(∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (𝐘).en l - P.τ * P.μ * b.q l) = _)
    ring

/-- a failed label has a letter beside it, or stays for the whole period -/
theorem fail_room (ω : (𝐘).Ω) {x : Pl d} {t : ℝ} (h : stt ω t x ≠ none) : (1:ℝ) / 16 ≤ (dtot ω : ℝ) / 16 + 3 / 4 * Tfail (J * 1) ω := by
  have T0 := Tfail_nonneg (Y := 𝐘) (β := J * 1) (by positivity) ω
  obtain ⟨⟨n, v, η⟩, u⟩ := ω
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have c : ∀ s, stt (Y := 𝐘) ⟨⟨0, v, η⟩, u⟩ s = η := fun s => by
      unfold stt
      have : Nt u s = 0 := by unfold Nt; simp
      show stk v η (Nt u s) = η
      rw [this]; rfl
    have hx : η x ≠ none := by rw [← c t]; exact h
    have k : (1:ℝ) ≤ Tfail (Y := 𝐘) (J * 1) ⟨⟨0, v, η⟩, u⟩ := by
      unfold Tfail; simp only [c]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      have a : (1:ℝ) ≤ J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne J)
      have b' : (1:ℝ) ≤ ((Finset.univ.filter fun x => η x ≠ none).card : ℕ) := by
        exact_mod_cast Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
      nlinarith
    have : (0:ℝ) ≤ (dtot (Y := 𝐘) ⟨⟨0, v, η⟩, u⟩ : ℝ) := Nat.cast_nonneg _
    linarith
  · have k : (1:ℝ) ≤ (dtot (Y := 𝐘) ⟨⟨n, v, η⟩, u⟩ : ℝ) := by
      have a : (v ⟨0, hn⟩).1.deg ≤ dtot (Y := 𝐘) ⟨⟨n, v, η⟩, u⟩ :=
        Finset.single_le_sum (f := fun k : Fin n => (𝐘).deg (v k).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      exact_mod_cast (deg_pos _).trans a
    linarith

/-! ### the probe factor -/
variable {T E : Type} [Fintype T] [Fintype E] (u : T → ℝ) (τ : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (lam : ℝ)

/-- readout of the failed labels times the affine factors of the letters -/
def fac (θ : (𝐘).Ω) (y : C.Fld) : ℂ :=
  W14.Probe.dens d u x lam y (C86B.failedQ b ε hor θ) * ∏ i : Fin θ.1.1, (factor b ε hor d 0 (θ.1.2.1 i) + leg d x lam y (eventOnly fun e => (τ (θ.2 i) (θ.1.2.1 i) e : ℂ)))

variable {x lam}
lemma leg_le (l0 : 0 ≤ lam) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) {f : Coord T (Pl d) E → ℂ} {K : ℝ} (hf : ∀ c, ‖f c‖ ≤ K) : ‖leg d x lam y f‖ ≤ lam * K / 2 := by
  unfold leg
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (b := ∑ _i : Fin 4, lam * (1 / 8) * K) ?_)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg l0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_le_pi_norm y i).trans hy) l0) (hf _) (norm_nonneg _) (by positivity)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith

/-- **the probe factor fits in the room** -/
theorem fac_le {B : ℝ} (hB : ∀ s v e, |τ s v e| ≤ B * (1 + (v.1.deg : ℝ))) (l0 : 0 ≤ lam) (l1 : lam ≤ 1 / (48 * (1 + |B|))) (θ : (𝐘).Ω) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) :
    ‖fac b ε hor u τ x lam θ y‖ ≤ Real.exp ((dtot θ : ℝ) / 8 + 3 / 4 * Tfail (J * 1) θ) := by
  have p : 0 < 48 * (1 + |B|) := by positivity
  have l2 : lam * (48 * (1 + |B|)) ≤ 1 := (le_div_iff₀ p).1 l1
  have B0 := abs_nonneg B
  have lb : 0 ≤ lam * |B| := mul_nonneg l0 B0
  have T0 := Tfail_nonneg (Y := 𝐘) (β := J * 1) (by positivity) θ
  have h1 : ‖W14.Probe.dens d u x lam y (C86B.failedQ b ε hor θ)‖ ≤ Real.exp ((dtot θ : ℝ) / 16 + 3 / 4 * Tfail (J * 1) θ) := by
    unfold W14.Probe.dens
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    by_cases hf : ∃ q : Pl d, ∃ t, stt θ t q ≠ none
    · obtain ⟨q, t, hf⟩ := hf
      refine le_trans ?_ (fail_room b ε hor (J := J) θ hf)
      refine (leg_le (K := 6) l0 hy fun c => ?_).trans (by linarith)
      rcases c with ⟨t, q⟩ | e
      · show ‖((C86B.failedQ b ε hor θ q (u t) : ℝ) : ℂ)‖ ≤ 6
        rw [Complex.norm_real]; exact C86B.failed_bound b ε hor θ q (u t)
      · show ‖(0:ℂ)‖ ≤ 6
        rw [norm_zero]; norm_num
    · push_neg at hf
      refine (leg_le (K := 0) l0 hy fun c => ?_).trans (by rw [mul_zero, zero_div]; exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by norm_num) T0))
      rcases c with ⟨t, q⟩ | e
      · show ‖((C86B.failedQ b ε hor θ q (u t) : ℝ) : ℂ)‖ ≤ 0
        have z : C86B.failedQ b ε hor θ q (u t) = 0 := by unfold C86B.failedQ; rw [hf q (u t)]; rfl
        rw [z]; simp
      · show ‖(0:ℂ)‖ ≤ 0
        rw [norm_zero]
  have h2 : ‖∏ i : Fin θ.1.1, (factor b ε hor d 0 (θ.1.2.1 i) + leg d x lam y (eventOnly fun e => (τ (θ.2 i) (θ.1.2.1 i) e : ℂ)))‖ ≤ Real.exp ((dtot θ : ℝ) / 16) := by
    have e : Real.exp ((dtot θ : ℝ) / 16) = ∏ i : Fin θ.1.1, Real.exp (((θ.1.2.1 i).1.deg : ℝ) / 16) := by
      rw [← Real.exp_sum, ← Finset.sum_div]; congr 2
      unfold dtot; push_cast; rfl
    rw [e, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have g1 : (1:ℝ) ≤ ((θ.1.2.1 i).1.deg : ℝ) := by exact_mod_cast deg_pos _
    have a1 : ‖factor b ε hor d 0 (θ.1.2.1 i)‖ ≤ 1 := by unfold factor; split_ifs <;> simp
    have a2 := leg_le (x := x) (K := |B| * (1 + ((θ.1.2.1 i).1.deg : ℝ))) l0 hy (f := eventOnly fun e => (τ (θ.2 i) (θ.1.2.1 i) e : ℂ)) fun c => by
      rcases c with c | e
      · show ‖(0:ℂ)‖ ≤ _
        rw [norm_zero]; positivity
      · show ‖((τ (θ.2 i) (θ.1.2.1 i) e : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real]; exact (hB _ _ e).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
    have a3 := Real.add_one_le_exp (((θ.1.2.1 i).1.deg : ℝ) / 16)
    have a4 := norm_add_le (factor b ε hor d 0 (θ.1.2.1 i)) (leg d x lam y (eventOnly fun e => (τ (θ.2 i) (θ.1.2.1 i) e : ℂ)))
    have a5 : lam * |B| ≤ 1 / 48 := by nlinarith
    have a6 : lam * (|B| * (1 + ((θ.1.2.1 i).1.deg : ℝ))) / 2 ≤ ((θ.1.2.1 i).1.deg : ℝ) / 16 := by nlinarith
    linarith
  unfold fac
  rw [norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

lemma leg_diff (f : Coord T (Pl d) E → ℂ) : Differentiable ℂ fun y : C.Fld => leg d x lam y f := by
  unfold leg
  exact Differentiable.fun_sum fun i _ => ((differentiable_apply i).const_mul _).mul_const _

theorem fac_diff (θ : (𝐘).Ω) : Differentiable ℂ (fac b ε hor u τ x lam θ) := by
  unfold fac W14.Probe.dens
  exact (leg_diff _).cexp.mul (dprod _ _ fun i => (differentiable_const _).add (leg_diff _))

lemma leg_real (y : Fin 4 → ℝ) {f : Coord T (Pl d) E → ℂ} (hf : ∀ c, (starRingEnd ℂ) (f c) = f c) : (starRingEnd ℂ) (leg d x lam (fun i => (y i : ℂ)) f) = leg d x lam (fun i => (y i : ℂ)) f := by
  unfold leg
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hf]

theorem fac_real (θ : (𝐘).Ω) (y : Fin 4 → ℝ) : (fac b ε hor u τ x lam θ fun i => (y i : ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.1
  unfold fac W14.Probe.dens
  rw [map_mul, ← Complex.exp_conj, map_prod, leg_real y fun c => by
    rcases c with ⟨t, q⟩ | e
    · exact Complex.conj_ofReal _
    · exact map_zero _]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_add, leg_real y fun c => by
    rcases c with c | e
    · exact map_zero _
    · exact Complex.conj_ofReal _]
  congr 1
  unfold factor; split_ifs <;> simp

lemma leg_meas {α : Type*} [MeasurableSpace α] (y : C.Fld) {f : α → Coord T (Pl d) E → ℂ} (hf : ∀ c, Measurable fun a => f a c) : Measurable fun a => leg d x lam y (f a) := by
  unfold leg
  exact Finset.measurable_sum _ fun i _ => (hf _).const_mul _

theorem fac_meas (hτ : ∀ v e, Measurable fun s => τ s v e) (y : C.Fld) : Measurable fun θ : (𝐘).Ω => fac b ε hor u τ x lam θ y := by
  refine meas_sigma fun c => ?_
  unfold fac W14.Probe.dens
  refine (Complex.measurable_exp.comp (leg_meas y fun q => ?_)).mul ?_
  · rcases q with ⟨t, q⟩ | e
    · refine Complex.measurable_ofReal.comp ?_
      exact (measurable_from_top (f := fun k : ℕ => C86B.residual b (stk c.2.1 c.2.2 k q))).comp ((Nt_meas2 c.1).comp (measurable_id.prodMk measurable_const))
    · exact measurable_const
  · show Measurable fun t : Fin c.1 → ℝ => ∏ i : Fin c.1, (factor b ε hor d 0 (c.2.1 i) + leg d x lam y (eventOnly fun e => (τ (t i) (c.2.1 i) e : ℂ)))
    refine Finset.measurable_prod _ fun i _ => measurable_const.add (leg_meas (d := d) (x := x) (lam := lam) y fun q => ?_)
    rcases q with q | e
    · exact measurable_const
    · exact Complex.measurable_ofReal.comp ((hτ _ e).comp (measurable_pi_apply i))
end

/-! ### the coefficient -/
section
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) {d J : ℕ} [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d

theorem f0_fac (hτ : 0 < D.τ) (hg : 0 ≤ D.g) {κ : ℝ} {Z : Finset (Sl d × Fin J)} (ω : Hs d) (θ : (𝐘).Ω) {F : ℂ}
    (hF : ‖F‖ ≤ Real.exp ((dtot θ : ℝ) / 8 + 3 / 4 * Tfail (J * 1) θ)) :
    ‖f0 b ε P hor d J κ Z ω θ (turn 1) * F‖ ≤ (GZ b ε P hor d J κ Z).toReal * Real.exp (-(κ * kZ 18 1 J Z θ)) := by
  have hT := Tfail_nonneg (Y := 𝐘) (β := J*1) (by positivity) θ
  have h1 : ‖swF b ε P hor d J (turn 1) θ / (jet (P.τ * P.μ) (J * 1) θ : ℂ) * F‖ ≤ 1 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (jet_nonneg _ _ _), div_mul_eq_mul_div]
    refine div_le_one_of_le₀ ?_ (jet_nonneg _ _ _)
    rw [← room b ε P hor hτ θ]
    exact mul_le_mul_of_nonneg_left hF (norm_nonneg _)
  have h2 : (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ ≤ Real.exp (-(κ * kZ 18 1 J Z θ)) := by
    unfold AR.tilt; rw [← Real.exp_neg]; refine Real.exp_le_exp.2 ?_
    have : 0 ≤ gtF D ε * Tfail (J*1) θ / 16 := by unfold gtF; positivity
    linarith
  have h3 : ‖(if veto b ε hor d J ω θ then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
  have p := (AR.tilt_pos (κ := κ) (Cs := 18) (τ := 1) (gt := gtF D ε) (M := J) (Z := Z) θ).le
  have q := inv_nonneg.2 p
  have G0 : 0 ≤ (GZ b ε P hor d J κ Z).toReal := ENNReal.toReal_nonneg
  have e : f0 b ε P hor d J κ Z ω θ (turn 1) * F = ((GZ b ε P hor d J κ Z).toReal : ℂ) * ((AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ : ℝ) *
      (swF b ε P hor d J (turn 1) θ / jet (P.τ * P.μ) (J * 1) θ * F) * if veto b ε hor d J ω θ then 1 else 0 := by unfold f0; ring
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg G0, Real.norm_of_nonneg q]
  calc _ ≤ (GZ b ε P hor d J κ Z).toReal * (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ * 1 * 1 := mul_le_mul (mul_le_mul le_rfl h1 (norm_nonneg _) (mul_nonneg G0 q)) h3 (norm_nonneg _) (by rw [mul_one]; exact mul_nonneg G0 q)
    _ ≤ _ := by rw [mul_one, mul_one]; gcongr

/-- the value at `turn 1` is real -/
lemma turn_real : (turn 1 : C.Fld) = fun i => (((if i = 3 then 1 else 0 : ℝ)) : ℂ) := by
  funext i; unfold turn; split_ifs <;> simp

variable {T E : Type} [Fintype T] [Fintype E] (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (τ : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (lam : ℝ)

include hD in
/-- **Definition C.3 for the probed primitives** -/
theorem ok5P {κ δ B : ℝ} (hκ : 0 ≤ κ) (hδ : δ ≤ 1 / 8) (hm : ∀ v e, Measurable fun s => τ s v e) (hB : ∀ s v e, |τ s v e| ≤ B * (1 + (v.1.deg : ℝ)))
    (l0 : 0 ≤ lam) (l1 : lam ≤ 1 / (48 * (1 + |B|))) (Z : (init b ε P hor d J κ).ι)
    (h : FH.R5.Ok5 (M := pmC d J P hor) (mGB d J) agB κ δ ((init b ε P hor d J κ).lab Z)) :
    FH.R5.Ok5 (M := pmP P hor d J u ρ x lam) (mGB d J) agB κ δ ((famP P hor d J u ρ x lam b ε κ τ).lab Z) := by
  have g0 : 0 ≤ D.g := by have t0 := hD.τpos; have as := FH.P.aStar_pos hD; unfold Local.g; positivity
  refine { conn := h.conn, m1 := h.m1, prob := h.prob, inside := h.inside, res := fun i => i.elim, dis := fun i => i.elim, A0 := h.A0, tri := fun i => i.elim, gd := ?_, mm := h.mm }
  have val : ∀ (ω : HB d J) G (θ : (𝐘).Ω × Bool) s y, ((famP P hor d J u ρ x lam b ε κ τ).lab Z).f ω G θ s y =
      (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 (turn 1) else 0) * fac b ε hor u τ x lam θ.1 y := fun _ _ _ _ _ => rfl
  refine ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun y => ⟨fun p => (if cfg b ε hor d J Z.1 p.2.1.1 then f0 b ε P hor d J κ Z.1 p.1.1.1 p.2.1.1 (turn 1) else 0) * fac b ε hor u τ x lam p.2.1.1 y, ?_, fun _ _ _ _ _ _ => rfl⟩,
    fun θ _ s _ => ⟨fun p q y h => ?_, fun ω G y hy => ?_, fun ω G => ?_, fun ω G y => ?_⟩⟩
  · refine Measurable.mul ((f0_jm (J := J) b ε hor P κ Z.1 (turn 1)).comp (Measurable.prodMk ?_ (measurable_fst.comp (measurable_fst.comp measurable_snd)))) ((fac_meas b ε hor u τ hm y).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    exact measurable_subtype_coe.comp ((@measurable_fst _ _ _ (mGB d J)).comp measurable_fst)
  · rw [val, val]; congr 1; exact f_reads b ε hor P κ Z.1 h.1 θ.1 (turn 1)
  · have hi : ((famP P hor d J u ρ x lam b ε κ τ).lab Z).ind ω G s = 1 := by
      haveI : IsEmpty ((famP P hor d J u ρ x lam b ε κ τ).lab Z).nF := inferInstanceAs (IsEmpty Empty)
      exact Finset.prod_of_isEmpty _
    rw [hi, mul_one, val]
    split_ifs with hc
    · by_cases hz : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0
      · refine (f0_fac b ε P hor hD.τpos g0 ω.1 θ.1 (fac_le b ε hor u τ hB l0 l1 θ.1 (hy.trans hδ))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ))) ENNReal.toReal_nonneg)
        refine le_trans ?_ (heads_le hD b ε hor Z.1 θ.1 (orient θ).2 hc hz)
        show (((((mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J Z.1).filter fun z => z.head = true).card : ℕ) : ℝ) ≤ _
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      · push_neg at hz
        obtain ⟨k, e⟩ := hz
        have z : f0 b ε P hor d J κ Z.1 ω.1 θ.1 (turn 1) = 0 := by
          unfold f0 swF
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp
        rw [z, zero_mul, norm_zero]; exact mul_nonneg h.A0 (Real.exp_pos _).le
    · rw [zero_mul, norm_zero]; exact mul_nonneg h.A0 (Real.exp_pos _).le
  · exact ((fac_diff b ε hor u τ θ.1).const_mul _).differentiableOn
  · rw [val, Complex.mul_im, fac_real, mul_zero, zero_add]
    have : (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 (turn 1) else 0).im = 0 := by
      split_ifs
      · rw [turn_real]; exact f0_re hD b ε P hor d J κ Z.1 ω.1 θ.1 _
      · rfl
    rw [this, zero_mul]
end

/-- **`StartP` is proved** -/
theorem startP : StartP := by
  intro D hD b ε P hor d J _ _ T E _ _ u ρ τ x c lam₀ B e0 hd h4 hκ hs0 hs hu hm hB h
  refine ⟨1 / (48 * (1 + |B|)), by positivity, fun lam l0 l1 => ?_⟩
  exact { ok := fun Z => ok5P hD b ε P hor u ρ τ x lam hκ hs hm hB l0.le l1 Z (h.ok Z), flag := fun _ => inferInstanceAs (IsEmpty Empty), size := h.size, B := h.B }

/-- **the admission of the probed primitives**, for the original `Spn (init …)`: the probed coefficient is nonzero only where the original one
at `turn 1` is. No hypothesis on the strengths. -/
theorem lokSP {D : Local} (b : SBas D) (ε κ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type}
    (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (τ : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (lam : ℝ) (Z : (init b ε P hor d J κ).ι) :
    R6.CN.LokS (M := pmP P hor d J u ρ x lam) (Spn (M := pmC d J P hor) (init b ε P hor d J κ)) ((famP P hor d J u ρ x lam b ε κ τ).lab Z) :=
  ⟨fun ω G θ s y h => spn_lok (init b ε P hor d J κ) Z ω G θ s (turn 1) (left_ne_zero_of_mul h), fun _ _ _ _ _ _ i => i.elim⟩
end FH.W19
#print axioms FH.W19.lokSP
#print axioms FH.W19.room
#print axioms FH.W19.startP
