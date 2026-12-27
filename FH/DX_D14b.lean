/-
FH.DX_D14b: one localised box of the proof of Theorem D.14 filled by Operations A and B: `box14`. The coefficient of the
inductive ratio `L` is at most `1/8`; all constants are chosen in the order of the text (lines 3373-3388).
-/
import FH.DX_D14a
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- `s²(1+log s)²` and `s²` are `o(s^{2+ρ})` -/
theorem ev_small {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) : ∀ᶠ s : ℝ in atTop, K * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + ρ) ∧
    K * s ^ 2 ≤ s ^ (2 + ρ) := by
  have h1 : Tendsto (fun s : ℝ => (1 + Real.log s) ^ 2 / s ^ ρ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => 1 / s ^ (ρ / 2) + Real.log s / s ^ (ρ / 2)) atTop (𝓝 0) := by
      have a1 := (tendsto_rpow_neg_atTop (show 0 < ρ / 2 by linarith))
      have a2 := (isLittleO_log_rpow_atTop (show 0 < ρ / 2 by linarith)).tendsto_div_nhds_zero
      have := a1.add a2
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [Real.rpow_neg hs.le, one_div]
    have := h2.pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [← add_div, div_pow, ← Real.rpow_natCast (s ^ (ρ / 2)), ← Real.rpow_mul hs.le]; norm_num
  have h3 := h1.const_mul |K|
  rw [mul_zero] at h3
  filter_upwards [h3.eventually_le_const one_pos, eventually_ge_atTop 1] with s h4 hs
  have h0 : 0 < s := by linarith
  have hp : 0 < s ^ ρ := by positivity
  rw [← mul_div_assoc, div_le_one hp] at h4
  have hl := Real.log_nonneg hs
  have e : s ^ (2 + ρ) = s ^ 2 * s ^ ρ := by rw [Real.rpow_add h0]; norm_num
  have h5 : K * (1 + Real.log s) ^ 2 ≤ |K| * (1 + Real.log s) ^ 2 := by gcongr; exact le_abs_self K
  have h6 : K ≤ |K| * (1 + Real.log s) ^ 2 := by
    have : 1 ≤ (1 + Real.log s) ^ 2 := by nlinarith
    nlinarith [le_abs_self K, abs_nonneg K]
  have hs2 : 0 ≤ s ^ 2 := by positivity
  rw [e]
  constructor
  · calc _ = s ^ 2 * (K * (1 + Real.log s) ^ 2) := by ring
      _ ≤ _ := by gcongr; linarith
  · calc _ = s ^ 2 * K := by ring
      _ ≤ _ := by gcongr; linarith

/-- the multiple of the period nearest to `x` -/
theorem near_mult {per : ℕ} (hp : 0 < per) {x : ℝ} (hx : 0 ≤ x) : ∃ m : ℕ, per ∣ m ∧ |(m : ℝ) - x| ≤ per / 2 := by
  have hp' : (0 : ℝ) < per := by exact_mod_cast hp
  refine ⟨per * ⌊x / per + 1 / 2⌋₊, dvd_mul_right _ _, ?_⟩
  have h1 := Nat.floor_le (show 0 ≤ x / per + 1 / 2 by positivity)
  have h2 := Nat.lt_floor_add_one (x / per + 1 / 2)
  have e : x = per * (x / per) := by field_simp
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

/-- Lemma D.15 with a choice of the constant values -/
theorem field15 {ρ : ℝ} (h : D_15 ρ) : ∃ Ctet C : ℝ, ∀ (gb Hv : ℝ), 0 ≤ gb → Ctet * gb < Hv → 0 < Hv → ∀ ηη > 0, ηη ≤ 1 → ∃ jmax N : ℕ,
    ∀ (n : ℕ) (w : Fin n → V3_D), {x : V3_D | V3_D.sq x ≤ Hv ^ 2} ⊆ convexHull ℝ (Set.range w) →
    ∀ g : Face → ℝ, (∀ f, |g f| ≤ gb) → ∑ f, g f = 0 → ∀ M : ℝ, (∀ k, Real.sqrt (V3_D.sq (w k)) ≤ M) → ∀ Hb, C * (gb + M) ≤ Hb →
    ∃ U pure exc κ, FieldOk g w Hb jmax U pure exc κ ∧ pure.card + exc.card ≤ N ∧
      ∑ q ∈ exc, ((2 : ℝ) ^ q.1)⁻¹ ^ (2 + ρ) < ηη ∧ ∀ q ∈ pure ∪ exc, 1 ≤ q.1 := by
  obtain ⟨Ctet, C, h⟩ := h
  refine ⟨Ctet, C, fun gb Hv hgb hHv hHv0 ηη hη hη1 => ?_⟩
  obtain ⟨jmax, N, h⟩ := h gb Hv hgb hHv ηη hη
  refine ⟨jmax, N, fun n w hw g hg hg0 M hM Hb hHb => ?_⟩
  obtain ⟨U, h1, h2, h3, pure, exc, h4, h5, h6, h7, h8, h9, h10⟩ := h n w hw g hg hg0 M hM
  have hne : Nonempty (Fin n) := by
    have : (0 : V3_D) ∈ convexHull ℝ (Set.range w) := hw (by simp [V3_D.sq]; positivity)
    obtain ⟨_, k, -⟩ := convexHull_nonempty_iff.1 ⟨_, this⟩
    exact ⟨k⟩
  classical
  let κ : ℕ × ℕ × ℕ × ℕ → Fin n := fun q => if hq : q ∈ pure then (h8 q hq).choose else hne.some
  have hκ : ∀ q ∈ pure, ∀ x ∈ dyCube q, U x = w (κ q) := fun q hq => by
    have := (h8 q hq).choose_spec
    simpa only [κ, dif_pos hq] using this
  refine ⟨U, pure, exc, κ, ⟨h1, h2, fun x => (h3 x).trans hHb, h5, h6, h7, hκ, h10⟩, h4, h9, fun q hq => ?_⟩
  by_contra h0
  have h0 : q.1 = 0 := by omega
  have hexc : q ∈ exc := by
    refine h10 q hq ⟨0, Or.inl ?_⟩
    have := (h5 q hq).2.1
    rw [h0] at this
    simpa using this
  have := Finset.single_le_sum (f := fun q : ℕ × ℕ × ℕ × ℕ => ((2 : ℝ) ^ q.1)⁻¹ ^ (2 + ρ)) (fun q _ => by positivity) hexc
  simp only [h0, pow_zero, inv_one, Real.one_rpow] at this
  linarith

set_option maxHeartbeats 2000000 in
/-- **One localised box** (lines 3373-3388). `C₈` bounds the anchors in units of `a = s^{-γ'}`. -/
theorem box14 (hσ : 0 < P₀.σ) (hσ1 : 40 * P₀.σ ≤ 1) (hcP : ∃ qP, CPis c qP) (hgap : c.cgap ≤ 1 / 4)
    (hA : OpA_19 P₀ c Pal) (hB : OpB A G14 P₀ c Pal) (hrec : D_10_13 A G14 P₀ c) (h15 : D_15 (20 * P₀.σ))
    (hfill : Core_fill14 P₀ c Pal) (C₈ : ℝ) (hC₈ : 0 ≤ C₈) :
    ∃ k, KOk P₀ c k ∧ ∃ K₁ s₁ : ℝ, 0 ≤ K₁ ∧ 1 ≤ s₁ ∧ ∀ (S : State) (D : ℝ), SOk P₀ (c.kk k) S → SPrior_D A (c.kk k) S D →
    Tori G14 (c.kk k) S D → ∀ L ≥ 1, P5At (c.kk k) Pal L S D → ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (ext : Ext),
    Near (c.kk k) Q → s₁ ≤ Q.s → Q.s ≤ D → ext.ok Q lam → Regular Pal S.P Q lam v →
    (∀ f, |v f| ≤ C₈ * Q.s ^ (-(γp P₀))) →
    lower (S.P.p * Q.vol - (L / 8 + K₁) * Q.s ^ (2 + 20 * P₀.σ)) (Zfree S 0 ext Q lam) := by
  classical
  obtain ⟨qP, hqP⟩ := hcP
  have hb0 : 0 < b₀ := by norm_num [b₀]
  have hper : 0 < b₀ * qP := Nat.mul_pos hb0 hqP.1
  have hcPv : c.cP = ((b₀ * qP : ℕ) : ℝ) := by rw [hqP.2]; push_cast; ring
  have hcP0 : 0 < c.cP := by rw [hcPv]; exact_mod_cast hper
  obtain ⟨CA, hCA, cA, hcA, hA⟩ := hA
  obtain ⟨cp, hcp, C', hrec⟩ := hrec
  obtain ⟨Ctet, C15, h15⟩ := field15 h15
  obtain ⟨C₇, hC₇, hfill⟩ := hfill
  -- `ḡ, H_v, M₀, C_H`
  set gb := C₈ + 4 with hgb
  set Hv := max (Ctet * gb) 0 + 1 with hHv
  obtain ⟨M₀, hM₀, nn, u, hhull, CH, hCH, hrec⟩ := hrec Hv (by positivity)
  set Mv := |C'| * M₀ with hMv
  set Hb := max (C15 * (gb + Mv)) Mv with hHb
  have hMv0 : 0 ≤ Mv := by positivity
  have hHb0 : 0 ≤ Hb := hMv0.trans (le_max_right _ _)
  obtain ⟨CB, hCB, hB⟩ := hB CH Mv
  -- `η`, then `j_max, N`
  set KA := CA * (8 * ((C₇ * Hb) ^ 2 + 1)) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  set ηη := min 1 (1 / (32 * (KA + 1))) with hηη
  have hη0 : 0 < ηη := by positivity
  have hη1 : KA * ηη ≤ 1 / 32 := by
    have h1 : ηη ≤ 1 / (32 * (KA + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨jmax, N, h15⟩ := h15 gb Hv (by positivity) (by have := le_max_left (Ctet * gb) 0; linarith) (by positivity) ηη hη0
    (min_le_left _ _)
  -- the mesh `M_g = 2^J`
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, jmax + 2 ≤ J ∧ (N : ℝ) * (CB * (4 * (1 / 2) ^ (20 * P₀.σ * J))) ≤ 1 / 32 := by
    have h1 : Tendsto (fun J : ℕ => (N : ℝ) * (CB * (4 * ((1 / 2 : ℝ) ^ (20 * P₀.σ)) ^ J))) atTop (𝓝 (N * (CB * (4 * 0)))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))).const_mul 4 |>.const_mul CB).const_mul _
    rw [mul_zero, mul_zero, mul_zero] at h1
    obtain ⟨J, h2, h3⟩ := ((h1.eventually_le_const (show (0 : ℝ) < 1 / 32 by norm_num)).and (eventually_ge_atTop (jmax + 2))).exists
    refine ⟨J, h3, ?_⟩
    rwa [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  -- `k₀`
  set k := 2 * c.cP * ((2 : ℝ) ^ J + 1) + 4 * P₀.B + 4 * c.cP with hk
  have hKOk : KOk P₀ c k := by unfold KOk; rw [hk]; have : 0 ≤ 2 * c.cP * ((2 : ℝ) ^ J + 1) := by positivity
                               linarith
  obtain ⟨Cm, Eg, hCm, hEg, hfill⟩ := hfill gb Hb jmax J hJ1 k le_rfl
  obtain ⟨C'', O, w₀, hC'', hO, hA⟩ := hA k hKOk Cm hCm
  -- thresholds of the records and of Operation B
  set κ : ℝ := 1 / 2 ^ (J + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨dB, ε₁, hε₁, ω, hω, hB⟩ := hB k hKOk κ hκ0 1 one_pos J
  obtain ⟨dR, hrec⟩ := hrec k hKOk κ hκ0 ε₁ hε₁
  obtain ⟨sf, hfill⟩ := hfill ω hω
  -- the size of `s`
  have hγ0 : 0 < γp P₀ := by unfold γp; linarith
  have hγ1 : γp P₀ ≤ 1 := by unfold γp; linarith
  have hρ : 0 < 20 * P₀.σ := by linarith
  have ev : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ sf ≤ s ∧ (2 : ℝ) ^ (J + 1) * (|dB| + |dR| + |w₀| + P₀.B + 4 * c.cP + 1) ≤ s ∧
      C₇ * Hb * s ^ (-(γp P₀)) ≤ cA ∧ 32 * (N * (CA * C'')) * s ^ 2 ≤ s ^ (2 + 20 * P₀.σ) ∧
      (N * O) * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + 20 * P₀.σ) ∧ Eg * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + 20 * P₀.σ) := by
    have h1 := (tendsto_rpow_neg_atTop hγ0).const_mul (C₇ * Hb)
    rw [mul_zero] at h1
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop sf, eventually_ge_atTop _, h1.eventually_le_const hcA,
      ev_small hρ (32 * (N * (CA * C''))), ev_small hρ (N * O), ev_small hρ Eg] with s a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5.2, a6.1, a7.1⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ev
  refine ⟨k, hKOk, N * (CB + 2) + 2, max s₁ 1, by positivity, le_max_right _ _, ?_⟩
  intro S D hS hprior htori L hL hP5 Q lam v ext hQ hsQ hQD hfit hreg hv
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hs₁ Q.s ((le_max_left _ _).trans hsQ)
  have eσ : S.P.σ = P₀.σ := hS.same.σ
  have eB : S.P.B = P₀.B := hS.same.B
  have eγ : γp S.P = γp P₀ := by unfold γp; rw [eσ]
  set s := Q.s with hs
  have hs0 : 0 < s := by linarith
  set a := s ^ (-(γp P₀)) with ha
  have ha0 : 0 < a := by positivity
  have haT : a ^ 2 * s ^ 3 = s ^ (2 + 20 * S.P.σ) := by
    rw [ha, eσ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
    congr 1; unfold γp; push_cast; ring
  have has : 1 ≤ a * s ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_add hs0]
    exact Real.one_le_rpow b1 (by push_cast; linarith)
  obtain ⟨hg0, hgb'⟩ := meanNorm_ok hreg ha0 b1 has hv
  -- the mesh side
  obtain ⟨m, hm1, hm2⟩ := near_mult hper (show 0 ≤ s / 2 ^ J by positivity)
  rw [← hcPv] at hm2
  obtain ⟨hm3, hm4⟩ := abs_le.1 hm2
  have hX : |dB| + |dR| + |w₀| + P₀.B + 4 * c.cP + 1 ≤ s / 2 ^ (J + 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hdd : s / 2 ^ J = 2 * (s / 2 ^ (J + 1)) := by rw [pow_succ]; field_simp
  have hB0 : (0 : ℝ) ≤ P₀.B := by positivity
  have q1 := abs_nonneg dB
  have q2 := abs_nonneg dR
  have q3 := abs_nonneg w₀
  have hmlow : s / 2 ^ (J + 1) ≤ m := by linarith
  have hmhi : (m : ℝ) ≤ 2 * (s / 2 ^ J) := by linarith
  have hmB : (m : ℝ) ≤ s / 2 ^ J + c.cP / 2 := by linarith
  have hm0' : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hmdB : dB ≤ m := by linarith [le_abs_self dB]
  have hmdR : dR ≤ m := by linarith [le_abs_self dR]
  have hJ4 : (4 : ℝ) ≤ 2 ^ J := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsJ : s / 2 ^ J ≤ s / 4 := by gcongr
  have hset : Set10 A G14 P₀ (c.kk k) S D κ m a := by
    refine ⟨hS, hprior, htori, (dvd_mul_right _ _).trans hm1, hm0, ?_, ?_⟩
    · show (m : ℝ) ≤ (1 - c.cgap) * D
      have h1 : 3 / 4 * D ≤ (1 - c.cgap) * D := by
        have : 0 ≤ D := by linarith
        nlinarith
      linarith
    · rw [eγ]
      have hms : (m : ℝ) ≤ s := by linarith
      constructor
      · have h1 : (m : ℝ) ^ (-(γp P₀)) ≤ (κ * s) ^ (-(γp P₀)) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          rw [hκ]; linarith [show 1 / 2 ^ (J + 1) * s = s / 2 ^ (J + 1) by ring]
        rw [Real.mul_rpow hκ0.le hs0.le] at h1
        have h2 : κ * κ ^ (-(γp P₀)) ≤ 1 := by
          nth_rewrite 1 [← Real.rpow_one κ]
          rw [← Real.rpow_add hκ0]
          exact Real.rpow_le_one hκ0.le hκ1 (by linarith)
        calc κ * (m : ℝ) ^ (-(γp P₀)) ≤ κ * (κ ^ (-(γp P₀)) * a) := by gcongr
          _ = (κ * κ ^ (-(γp P₀))) * a := by ring
          _ ≤ 1 * a := by gcongr
          _ = a := one_mul a
      · have h1 : a ≤ (m : ℝ) ^ (-(γp P₀)) := Real.rpow_le_rpow_of_nonpos hm0' hms (by linarith)
        have h2 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).2 hκ1
        have : 0 ≤ (m : ℝ) ^ (-(γp P₀)) := by positivity
        nlinarith
  -- records at a common phase, outside the excluded phases
  obtain ⟨Θ, hΘ1, hΘ2, hΘ3, hrec⟩ := hrec S D m a hset hmdR qP hqP hm1 Q.ph.o
  obtain ⟨Θb, hΘb, hfill⟩ := hfill S hS Q lam v ext hQ b2 hfit hreg (by rw [eγ]; exact hgb') qP hqP m hm1 hm2
  obtain ⟨θ, hθ, hθb⟩ : ∃ θ ∈ Θ, θ ∉ Θb := by
    by_contra hcon
    push_neg at hcon
    have h1 := (hΘ3.trans (measure_mono hcon)).trans hΘb
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  obtain ⟨vv, r, hr⟩ := hrec θ hθ
  have hvv : ∀ i, Real.sqrt (V3_D.sq (vv i)) ≤ Mv := fun i => (hr i).1.2.trans (by rw [hMv]; gcongr; exact le_abs_self _)
  -- the field, after the velocities
  obtain ⟨U, pure, exc, κf, hF, hcard, hηs, hq1⟩ := h15 nn vv (hhull vv fun i => (hr i).1) (meanNorm S.P a Q lam) hgb' hg0 Mv hvv Hb
    (le_max_left _ _)
  obtain ⟨n1, Sl, V, rV, hSl, hvol, hVs, hpure, hexc, hglue⟩ := hfill θ ⟨hΘ2 hθ, hθb⟩ nn vv U pure exc κf
    (fun i => (hvv i).trans (le_max_right _ _)) (by rw [eγ]; exact hF)
  have hqJ : ∀ q ∈ pure ∪ exc, 1 ≤ q.1 ∧ q.1 ≤ J ∧ q.1 + 2 ≤ J := fun q h => ⟨hq1 q h, by have := (hF.idx q h).1; omega, by
    have := (hF.idx q h).1; omega⟩
  have h2m : 2 ^ J * (m : ℝ) ≤ 2 * s := by
    rw [← le_div_iff₀' (by positivity)]; calc (m : ℝ) ≤ 2 * (s / 2 ^ J) := hmhi
      _ = _ := by ring
  have hVle : ∀ q ∈ pure ∪ exc, (V q).s ≤ s ∧ (m : ℝ) ≤ (V q).s := by
    intro q h
    obtain ⟨h1, h2, -⟩ := hqJ q h
    rw [hVs q h]
    constructor
    · have e1 : (2 : ℝ) ^ J = 2 ^ (J - q.1) * 2 ^ q.1 := by rw [← pow_add]; congr 1; omega
      have e2 : (2 : ℝ) ≤ 2 ^ q.1 := by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h1
      have : (0 : ℝ) ≤ 2 ^ (J - q.1) * m := by positivity
      nlinarith
    · exact le_mul_of_one_le_left hm0'.le (one_le_pow₀ (by norm_num))
  have hrat : ∀ q ∈ pure ∪ exc, DR.RatioBelowv (c.kk k) Pal S L (V q).s := fun q h Q' lam' v' J' e h1 h2 h3 h4 h5 h6 h7 =>
    hP5 Q' lam' v' J' e h1 h2 (by linarith [(hVle q h).1]) h4 h5 h6 h7
  have key := hglue (fun q => S.P.p * (V q).vol - if q ∈ exc then errA S.P CA C'' O L (C₇ * Hb * a) (2 ^ (J - q.1) * m)
        else errB S.P CB L a 1 (2 ^ (J - q.1)) m) fun t ht q hq e he => by
    beta_reduce
    by_cases hqe : q ∈ exc
    · rw [if_pos hqe, ← hVs q hq]
      have hmV := (hVle q hq).2
      exact hA S hS.toMOk (V q) (rV q t) (C₇ * Hb * a) L e (hexc q hqe).1 (by rw [eB]; linarith) (by linarith [le_abs_self w₀]) he
        ((by have := (hexc q hqe).2 t ht; rwa [eγ] at this)) (by positivity) b4 hL (hrat q hq)
    · rw [if_neg hqe]
      have hqp : q ∈ pure := (Finset.mem_union.1 hq).resolve_right hqe
      obtain ⟨g1, g2, g3, g4, g5, g6, ⟨i, g7⟩, g8⟩ := hpure q hqp
      obtain ⟨-, r1, r2, ⟨j, r3⟩, r4⟩ := hr (κf q)
      refine hB (J - q.1) (by have := hqJ q hq; omega) (by omega) S D m a hset hmdB qP hqP hm1 (vv (κf q)) (r (κf q)) r4
        (fun f => (abs_dot_le f _).trans (hvv _)) (V q) (rV q t) L e he g1 g2 g3 g4 (hVs q hq) ?_ ?_ ⟨i - j, ?_⟩ ?_ hL (hrat q hq)
      · have := dvd_sub g5 r1; simpa using this
      · have := dvd_sub g6 r2; simpa using this
      · rw [g7]
        show θ + i * c.cP = (r (κf q)).y.2 + ((i - j : ℤ) : ℝ) * c.cP
        rw [r3]; push_cast; ring
      · have := g8 t ht; rwa [eγ] at this
  refine le_trans ?_ key
  rw [EReal.coe_le_coe_iff, ← eσ]
  exact sum_fill (by rw [eσ]; exact hσ) (by rw [eσ]; linarith) hCA.le hCB.le hC'' hO (by linarith) b1 hm0 hmhi h2m haT pure exc hF.disj
    hcard (fun q h => ⟨(hqJ q h).1, (hqJ q h).2.1⟩) (by rw [eσ]; exact hηs.le) (fun q => (V q).vol) hvol S.P.p hη1 (by rw [eσ]; exact hJ2)
    (by rw [eσ]; exact b5) (by rw [eσ]; exact b6) (by rw [eσ]; exact b7)

#print axioms ev_small
#print axioms field15
#print axioms box14
end FH
