/-
FH.F_Cite5: steps of the proofs of F.4 and F.12 that are applications or arithmetic.
F.4 (l. 3608): the hypotheses of assertion P on the cubes of the partition. F.12 (l. 3742, 3752): (F20) and the line "Pins", from F.5.
-/
import FH.F_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-! ## F.4: assertion P on a cube of the partition -/
/-- l. 3608: `l_S = |b|^{-1/(γ+δ)}`; if `1 ≤ w ≤ l_S` then (B10) holds at `w`, for every price -/
theorem B10_of_lS {P : Params} (hγ : 0 < P.γ) (hδ : 0 < P.δ) {w : ℝ} (hw : 1 ≤ w) {b : Fin 3 → ℝ} (hb : b = 0 ∨ w ≤ n3 b ^ (-(1 / (P.γ + P.δ)))) (H : ℝ≥0∞) :
    B10 P w H b := by
  have h0 : 0 < w := by linarith
  have hr : 0 ≤ min (w ^ (-P.γ)) (w ^ (-P.δ) * amp P H w) := le_min (by positivity) (mul_nonneg (by positivity) (amp_pos _ _ h0).le)
  rcases hb with rfl | hb
  · simpa [B10, n3] using hr
  have hn : 0 ≤ n3 b := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with h | hpos
  · unfold B10; rw [← h]; exact hr
  have hb' : n3 b ≤ w ^ (-(P.γ + P.δ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos h0 hb (by linarith : -(P.γ + P.δ) ≤ 0)
    rwa [← Real.rpow_mul hn, show -(1 / (P.γ + P.δ)) * -(P.γ + P.δ) = 1 by field_simp, Real.rpow_one] at h1
  refine hb'.trans (le_min (Real.rpow_le_rpow_of_exponent_le hw (by linarith)) ?_)
  calc w ^ (-(P.γ + P.δ)) = w ^ (-P.δ) * w ^ (-P.γ) := by rw [← Real.rpow_add h0]; congr 1; ring
    _ ≤ _ := by gcongr; exact le_max_left _ _

/-- Every hypothesis of P at a cube `S` of side `w ≤ w₀` follows from those of F.4, except one: `r_i ≤ w/K` for the flags kept in `S`
(`hscale`): a flag whose reserved ball lies in `S` has only `32 r_i ≤ w`. Lemma B.9(1) discards the others, so the text supplies it. -/
theorem P_on_cell (hX : FixOk X) {P : Params} (hP : SameP X.P₀ P) {Λ r₀ w w₀ : ℝ} {Φ : MPot} (hAP : AssertP rk X P Λ r₀ Φ w) (hw : 1 ≤ w) (hww : w ≤ w₀)
    {H Ha : ℝ≥0∞} (hH : er (cstar P * w₀ ^ P.ξ₁) ≤ H) (hB9 : B9 P w₀ H Ha) {b : Fin 3 → ℝ} (hb : b = 0 ∨ w ≤ n3 b ^ (-(1 / (P.γ + P.δ))))
    {S : Box} (hS : S.IsCube) (hSs : S.s = w) {lam : Record} (hl : Unrestr S lam) {ext : ExtM} (he : ext.fits S lam) {G : Graph} (hG : GraphOk S G)
    (hch : ∀ i, Λ - w₀ ^ (-P.δ) ≤ (G.edge i).charge) {Fl : List Flag} (hr0 : ∀ F ∈ Fl, r₀ ≤ F.r)
    (hin : ∀ F ∈ Fl, Q3 F.x (16 * F.r) ⊆ S.set) (hdis : Fl.Pairwise fun F F' => Disjoint (Q3 F.x (16 * F.r)) (Q3 F'.x (16 * F'.r)))
    (hrho : ∀ F ∈ Fl, 0 ≤ F.rho ∧ F.rho ≤ 1 + w₀ ^ (-P.δ)) (hlaw : ∀ F ∈ Fl, ∑' ph, F.law ph = 1) (hscale : ∀ F ∈ Fl, F.r ≤ w / P.K) :
    upper (Zw rk P (gOf Ha) b Φ ext S lam G H Fl fun _ => 1) (P.p * S.vol + X.C₁ * n3 b ^ 2 * S.vol + X.C₂ * w ^ (2 + P.σ)) := by
  have h0 : 0 < w := by linarith
  have hδ : 0 < P.δ := by rw [same_δ hP]; unfold Params.δ; linarith [hX.g11.1]
  have hγ : 0 < P.γ := by rw [hP.2.1]; linarith [hX.g12.2.2, θ_pos hX]
  have hξ : 0 < P.ξ₁ := by rw [same_ξ hP]; exact ξ_pos hX
  have hd := Real.rpow_le_rpow_of_nonpos h0 hww (by linarith : -P.δ ≤ 0)
  refine hAP S H Ha b lam ext G Fl hS hSs (le_trans (ENNReal.ofReal_le_ofReal ?_) hH) (B9_mono hδ.le h0 hww hB9) (B10_of_lS hγ hδ hw hb H) hl he hG
    (fun i => by linarith [hch i]) ⟨fun F hF => ⟨hr0 F hF, hscale F hF⟩, hin, hdis, fun F hF => ⟨(hrho F hF).1, by linarith [(hrho F hF).2]⟩, hlaw⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le hww hξ.le) (cstar_pos P).le

/-! ## F.12 -/
/-- (F20): `a H_* ≥ c D^{c₁*}`, for every price in the range, band and `H = ∞` included -/
theorem F20_ineq (hX : FixOk X) {c : Case} (hP : SameP X.P₀ c.P) (hD : 1 ≤ c.D) (hR : Range c) :
    min 1 (cstar X.P₀) * c.D ^ X.c₁ ≤ c.a * c.Hs := by
  have h0 : 0 < c.D := by linarith
  have ha : 0 < c.a := amp_pos _ _ h0
  have hγa : c.D ^ (-X.P₀.γ) ≤ c.a := by rw [← hP.2.1]; exact le_max_left _ _
  have hm0 : 0 < min 1 (cstar X.P₀) := lt_min one_pos (cstar_pos _)
  have case1 : min 1 (cstar X.P₀) * c.D ^ X.c₁ ≤ c.a * (c.a * c.D) := by
    calc _ ≤ 1 * c.D ^ X.c₁ := by gcongr; exact min_le_left _ _
      _ ≤ c.D ^ (1 - 2 * X.P₀.γ) := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hD hX.g7.2.1.le
      _ = c.D ^ (-X.P₀.γ) * (c.D ^ (-X.P₀.γ) * c.D) := by
        nth_rewrite 4 [← Real.rpow_one c.D]
        rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
      _ ≤ _ := by gcongr
  unfold Case.Hs
  rcases le_total c.H (er (c.a * c.D)) with h | h
  swap
  · rw [min_eq_right h, ENNReal.toReal_ofReal (by positivity)]; exact case1
  rw [min_eq_left h]
  have hfin : c.H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hp := hX.g12.1
  have hξ := ξ_pos hX
  have hcs := cstar_pos X.P₀
  have hx : 0 < c.D ^ X.P₀.ξ₁ := Real.rpow_pos_of_pos h0 _
  have hR' : cstar X.P₀ * c.D ^ X.P₀.ξ₁ ≤ c.H.toReal := by
    have := ENNReal.toReal_mono hfin hR
    rwa [same_cstar hP, same_ξ hP, ENNReal.toReal_ofReal (by positivity)] at this
  have hpos : 0 < c.H.toReal := lt_of_lt_of_le (by positivity) hR'
  have hexp : (1 - X.P₀.p₁) * X.P₀.ξ₁ = X.P₀.ξ₁ - X.P₀.θ₁ := by unfold Params.ξ₁; field_simp
  have hmin : min (c.D ^ (-X.P₀.θ₁)) (c.H.toReal ^ (-X.P₀.p₁)) ≤ c.a := by
    unfold Case.a amp
    rw [hP.2.2.2.2.1, hP.2.2.2.2.2.1, ← ENNReal.toReal_rpow]; exact le_max_right _ _
  have e0 : c.D ^ X.c₁ ≤ c.D ^ ((1 - X.P₀.p₁) * X.P₀.ξ₁) := Real.rpow_le_rpow_of_exponent_le hD hX.g7.2.2.le
  rcases min_le_iff.1 hmin with h1 | h1
  · -- the first entry: `a ≥ D^{-θ₁}`
    calc _ ≤ cstar X.P₀ * c.D ^ ((1 - X.P₀.p₁) * X.P₀.ξ₁) := mul_le_mul (min_le_right _ _) e0 (by positivity) hcs.le
      _ = c.D ^ (-X.P₀.θ₁) * (cstar X.P₀ * c.D ^ X.P₀.ξ₁) := by rw [hexp, sub_eq_add_neg, Real.rpow_add h0]; ring
      _ ≤ _ := by gcongr
  · -- the second: `a ≥ H^{-p₁}`
    by_cases hb : c.H.toReal ≤ c.D ^ X.P₀.ξ₁
    · have h2 : c.D ^ (-X.P₀.θ₁) ≤ c.a := by
        refine le_trans ?_ h1
        have := Real.rpow_le_rpow_of_nonpos hpos hb (by linarith : -X.P₀.p₁ ≤ 0)
        refine le_trans (le_of_eq ?_) this
        rw [← Real.rpow_mul h0.le]; congr 1; unfold Params.ξ₁; field_simp
      calc _ ≤ cstar X.P₀ * c.D ^ ((1 - X.P₀.p₁) * X.P₀.ξ₁) := mul_le_mul (min_le_right _ _) e0 (by positivity) hcs.le
        _ = c.D ^ (-X.P₀.θ₁) * (cstar X.P₀ * c.D ^ X.P₀.ξ₁) := by rw [hexp, sub_eq_add_neg, Real.rpow_add h0]; ring
        _ ≤ _ := by gcongr
    · have h3 := (not_le.1 hb).le
      calc _ ≤ 1 * c.D ^ ((1 - X.P₀.p₁) * X.P₀.ξ₁) := mul_le_mul (min_le_left _ _) e0 (by positivity) zero_le_one
        _ = (c.D ^ X.P₀.ξ₁) ^ (1 - X.P₀.p₁) := by rw [one_mul, ← Real.rpow_mul h0.le]; congr 1; ring
        _ ≤ c.H.toReal ^ (1 - X.P₀.p₁) := Real.rpow_le_rpow hx.le h3 (by linarith [hX.g12.2.1])
        _ = c.H.toReal ^ (-X.P₀.p₁) * c.H.toReal := by
          nth_rewrite 3 [← Real.rpow_one c.H.toReal]
          rw [← Real.rpow_add hpos]; congr 1; ring
        _ ≤ _ := by gcongr

theorem T_nn {c : Case} (h : 0 ≤ c.D) : 0 ≤ c.T := by unfold Case.T TT; positivity
/-- `H_* EM ≤ C_λ D^δ T`: case (i) of F.5 with `A ≤ C_A T`, case (ii) with `H_* ≤ aD`, case (iii) `M = 0`. -/
theorem pins_mean (h5 : F_5 rk X) (hX : FixOk X) (Cb CA cρ : ℝ) (hcρ : 0 < cρ) (ℓ : ℝ≥0∞) : ∃ C > 0, ∀ c w gg, WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop,
    er (c n).Hs * (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) ≤ er (C * (c n).D ^ X.P₀.δ * (c n).T) := by
  obtain ⟨h1, h2, h3⟩ := h5
  obtain ⟨C1, hC1, h1⟩ := h1 Cb CA
  have hδ : 0 ≤ X.P₀.δ := by unfold Params.δ; linarith [hX.g11.1]
  have hTA : ∀ {c w gg}, WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, 1 ≤ (c n).D ∧ 0 ≤ (c n).T := fun h =>
    (h.sq.top.eventually_ge_atTop 1).mono fun n hn => ⟨hn, T_nn (zero_le_one.trans hn)⟩
  have caseI : ∀ c w gg, WSq rk X Cb CA cρ ℓ c w gg → (∀ n, gg n = 0) → (∀ n, (w n).adm = false ∨ ℓ = 0) → ∀ᶠ n in atTop,
      er (c n).Hs * (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) ≤ er (C1 * (|CA| + 1) * (c n).D ^ X.P₀.δ * (c n).T) := by
    intro c w gg hw hg hc
    filter_upwards [(h1 cρ ℓ c w gg hw hg hc).1, hTA hw] with n hn hT
    refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [same_δ (hw.sq.pri n).same]
    have hD0 : 0 ≤ (c n).D := by linarith [hT.1]
    have : (w n).A (c n) (gg n) ≤ (|CA| + 1) * (c n).T := (hw.small n).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self CA]) hT.2)
    calc _ ≤ C1 * (c n).D ^ X.P₀.δ * ((|CA| + 1) * (c n).T) := by gcongr
      _ = _ := by ring
  by_cases hℓ : ℓ = 0
  · refine ⟨C1 * (|CA| + 1), by positivity, fun c w gg hw => ?_⟩
    refine caseI c w gg hw (fun n => ?_) fun n => .inr hℓ
    rcases hw.gauge with h | h | h
    · exact (h n).1
    · exact (h.1 n).1
    · exact absurd hℓ h.2
  obtain ⟨C2, hC2, h2⟩ := h2 Cb CA cρ hcρ ℓ hℓ
  refine ⟨max (C1 * (|CA| + 1)) C2, lt_max_of_lt_right hC2, fun c w gg hw => ev_of_sub fun s hs hf => ?_⟩
  have hsub : WSq rk X Cb CA cρ ℓ (c ∘ s) (w ∘ s) (gg ∘ s) := ⟨hw.sq.sub hs, fun _ => hw.rng _, fun _ => hw.ok _, hw.lim.comp hs.tendsto_atTop,
    hw.gauge.imp (fun h n => h _) (Or.imp (fun h => ⟨fun n => h.1 _, h.2⟩) fun h => ⟨fun n => h.1 _, h.2⟩), fun _ => hw.small _⟩
  have up : ∀ {n x}, 0 ≤ (c n).T → 1 ≤ (c n).D → x ≤ max (C1 * (|CA| + 1)) C2 → er (x * (c n).D ^ X.P₀.δ * (c n).T) ≤ er (max (C1 * (|CA| + 1)) C2 * (c n).D ^ X.P₀.δ * (c n).T) :=
    fun {n x} hT hD hx => ENNReal.ofReal_le_ofReal (by have := Real.rpow_nonneg (by linarith : 0 ≤ (c n).D) X.P₀.δ; gcongr)
  rcases hw.gauge with h | h | h
  · rcases dich fun n => (w (s n)).adm = false with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
    · have hst : WSq rk X Cb CA cρ ℓ (c ∘ s ∘ t) (w ∘ s ∘ t) (gg ∘ s ∘ t) := ⟨hsub.sq.sub ht, fun _ => hw.rng _, fun _ => hw.ok _, hsub.lim.comp ht.tendsto_atTop,
        .inl fun n => h _, fun _ => hw.small _⟩
      obtain ⟨n, hn, hT⟩ := ((caseI _ _ _ hst (fun n => (h _).1) fun n => .inl (h' n)).and (hTA hst)).exists
      exact hf (t n) (hn.trans (up hT.2 hT.1 (le_max_left _ _)))
    · obtain ⟨n, hT⟩ := ((hTA hsub)).exists
      have hH : (c (s (t 0))).H = ⊤ := (h _).2.resolve_left (h' 0)
      apply hf (t 0)
      rw [(h3 Cb CA cρ ℓ c w gg hw _ hH).2, mul_zero]; exact zero_le _
  · exact absurd h.2 hℓ
  · obtain ⟨n, hn, hT⟩ := ((h2 _ _ _ hsub fun n => ⟨(h.1 _).1, (h.1 _).2.1⟩).1.and (hTA hsub)).exists
    apply hf n
    simp only [Function.comp] at hn hT
    set c0 := c (s n)
    have hD0 : 0 < c0.D := by linarith [hT.1]
    have ha : 0 < c0.a := amp_pos _ _ hD0
    have hHs : c0.Hs ≤ c0.a * c0.D := by
      unfold Case.Hs
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right c0.H (er (c0.a * c0.D)))
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hHs) hn).trans (le_trans ?_ (up hT.2 hT.1 (le_max_right _ _)))
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1D := Real.one_le_rpow hT.1 hδ
    calc c0.a * c0.D * (C2 * c0.a * c0.D ^ 2) = C2 * 1 * c0.T := by unfold Case.T TT Case.a; ring
      _ ≤ C2 * c0.D ^ X.P₀.δ * c0.T := by have := hT.2; gcongr

/-- The line "Pins" (l. 3752): `C log D (r/D) D^{-κ_d} H_* EM ≤ (r/D) D^{-κ_d/2} T` for large `D`, by `δ < κ_d/4`. -/
theorem F12_pins (h5 : F_5 rk X) (hX : FixOk X) (Cb CA cρ : ℝ) (hcρ : 0 < cρ) (ℓ : ℝ≥0∞) (C0 : ℝ) (hC0 : 0 ≤ C0) : ∀ c w gg, WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r →
    er (C0 * Real.log (c n).D * (r / (c n).D) * (c n).D ^ (-X.κd)) * (er (c n).Hs * (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞))) ≤
      er (r / (c n).D * ((c n).D ^ (-X.κd / 2) * (c n).T)) := by
  obtain ⟨C, hC, h⟩ := pins_mean h5 hX Cb CA cρ hcρ ℓ
  intro c w gg hw
  have hδσ : X.P₀.δ = X.P₀.σ / 8 := rfl
  have g := hX.g11
  have hσ := g.1
  filter_upwards [h c w gg hw, hw.sq.top.eventually_ge_atTop 1,
    hw.sq.top.eventually (small_pow (show X.P₀.σ + -X.κd + X.P₀.δ < -X.κd / 2 by linarith [g.2.2.2.2.2.2]) (C0 / X.P₀.σ * C) one_pos)] with n hn hD hs r hr
  have h0 : 0 < (c n).D := by linarith
  have hT : 0 ≤ (c n).T := by unfold Case.T TT; positivity
  have hl := Real.log_nonneg hD
  refine (mul_le_mul' le_rfl hn).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log (c n).D ≤ (c n).D ^ X.P₀.σ / X.P₀.σ := Real.log_le_rpow_div h0.le hσ
  rw [Real.rpow_add h0, Real.rpow_add h0, one_mul] at hs
  have hrT : 0 ≤ r / (c n).D * (c n).T := by positivity
  calc _ ≤ C0 * ((c n).D ^ X.P₀.σ / X.P₀.σ) * (r / (c n).D) * (c n).D ^ (-X.κd) * (C * (c n).D ^ X.P₀.δ * (c n).T) := by gcongr
    _ = C0 / X.P₀.σ * C * ((c n).D ^ X.P₀.σ * (c n).D ^ (-X.κd) * (c n).D ^ X.P₀.δ) * (r / (c n).D * (c n).T) := by ring
    _ ≤ (c n).D ^ (-X.κd / 2) * (r / (c n).D * (c n).T) := by gcongr
    _ = _ := by ring

#print axioms P_on_cell
#print axioms F20_ineq
#print axioms F12_pins
end FH
