/-
FH.GR_17: Theorem G.17, (G34) and (G35), derived from G.14 (G29), G.15, G.16, exact cutting along the planes of the inner cube (B.7(2), B.6), the
proof of F.4 for one box with its constants shown, |p| ≤ C and Theorem C.11 at the side `D`. The derivation discharges the hypotheses of every
citation: evenness and range of the torus side, local inputs of G.9 on tori up to `(1-e)D` (not covered by "sides ≤ (1-c_gap)D" taken literally), the
ranges (B9), (B10), (G30), `H ≥ c_* w^{ξ₁}` on the frame, the trivial case, and all volume errors. No axioms, no `sorry`.
-/
import FH.GR_Frame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-! ## G.14 with its constants shown -/
/-- (G29) with given constants: second half of `G_14` -/
def G29 (rk : RankRule) (M : Model) (h : HC) (Cper e2s : ℝ) : Prop := ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0, ∀ F : Fix3, F.Ok → F.θ = θ →
  F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d →
    Set14 rk M F q h s₀ CK L₁ μ m d J R → (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d
/-- (G28) at `a = a₀d^{-γ}` with given constants -/
def G28 (rk : RankRule) (M : Model) (h : HC) (cper Cper e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr,
  ∀ a0 > 0, ∀ z : Fin 3 → ℝ, ∀ et > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) →
      cper * sq3 z - et ≤ ((a0 * (d : ℝ) ^ (-F.γ)) ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a0 * (d : ℝ) ^ (-F.γ) * z i) - (prm M F q μ m).p) ∧
      ((a0 * (d : ℝ) ^ (-F.γ)) ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a0 * (d : ℝ) ^ (-F.γ) * z i) - (prm M F q μ m).p) ≤ Cper * sq3 z + et
theorem G14_split (h14 : G_14 rk M) (h : HC) : ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, G28 rk M h cper Cper e2s ∧ G29 rk M h Cper e2s := by
  obtain ⟨cp, hc, Cp, hC, e2, he, H⟩ := h14 h
  refine ⟨cp, hc, Cp, hC, e2, he, fun F hF hτ s₀ => ?_, fun θ h0 h1 => ?_⟩
  · obtain ⟨Cθ, -, H⟩ := H F.θ hF.θ.1 hF.θ.2
    obtain ⟨CK, hK, t, H, -⟩ := H F hF rfl hτ s₀
    refine ⟨CK, hK, t, fun a0 ha z et het => ?_⟩
    obtain ⟨d0, H⟩ := H a0 ha z et het
    exact ⟨d0, fun q hq L₁ μ m d J R hd hs hE => (H q hq L₁ μ m d J R hd hs hE _ (Or.inl rfl))⟩
  · obtain ⟨Cθ, hθ, H⟩ := H θ h0 h1
    refine ⟨Cθ, hθ, fun F hF ht hτ s₀ => ?_⟩
    obtain ⟨CK, hK, t, -, H⟩ := H F hF ht hτ s₀
    refine ⟨CK, hK, t, fun Cy hy => ?_⟩
    obtain ⟨d0, H⟩ := H Cy hy
    exact ⟨d0, fun q hq L₁ μ m d J R hd hs hE z hz => (H q hq L₁ μ m d J R hd hs hE z hz).1⟩

/-! ## named assumptions -/

/-- NAMED. "The pressure satisfies `|p| ≤ C`", microscopic, for slopes of the window. -/
def Pbd (M : Model) : Prop := ∃ Cp > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ D μ m, 1 ≤ D → InI M F q D μ →
  |(prm M F q μ m).p| ≤ Cp
/-- NAMED. Theorem C.11 at the side `D` itself: the reference prefix exists and obeys (A1). It follows from S-prior(`D`), as the sides needed are
`≤ 2(log(2+D))^M`. The proof of G.17 uses it without a citation. -/
def C11D (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ d0 : ℝ, ∀ q : Par, ∀ D, d0 ≤ D →
  SPrAll rk M F q t s₀ D → ∀ μ m, InI M F q D μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ D)
/-- NAMED. Exact cutting: fix the words and crossing moves at `∂Q'` (event `𝓔` reads only these), cut the rest along the 26 boxes (B.7(2)). Seam area
at most `C D²`; the crossing moves of `∂Q'` are integrated once, in `coreInt`. -/
def Cut27 (M : Model) : Prop := ∃ Cc > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (Q Q' : Box) (e w Cq Ce : ℝ)
  (lam : Record) (ext : ExtM) (b : Fin 3 → ℝ) (z0 : ℝ), 0 < e → e ≤ 1 / 20 → 64 ≤ e * Q.s → Q.IsCube → InnerOk Q Q' e → WallOk Q lam ext → n3 b ≤ 1 →
  0 ≤ z0 → z0 ≤ 1 → InI M F q Q.s μ → PotOkM q.ε₀ (Pref M F q μ Q.s) →
  Zu M F q μ m Q.s z0 b ext Q lam (fun fl => @ite _ (EvE Q' Q.s Cq Ce fl) (Classical.propDecidable _) 1 0) ≤
    er (Real.exp (Cc * Q.s ^ 2)) * coreInt M F q μ m Q.s z0 b Q' (EvE Q' Q.s Cq Ce) *
      ∏ i ∈ frI, ⨆ (lam' : Record) (_ : Unrestr (fbox Q Q' w i) lam'), Zu M F q μ m Q.s z0 b .open_ (fbox Q Q' w i) lam' (fun _ => 1)
/-- NAMED. The proof of Lemma F.4 for one box `R` with all sides at least `w` and one constant field in the range (B10) at `w`, constants shown: cubes of width at
most `w`, graded towards the faces; P on widths `≥ 3D_f/2` (`C₁|b|²`, `C₂w^{2+σ}`), (F8) below (`C_bare|b|²`, area), seams (area). P at side `s` is for the
prefix at `s`, the kernel carries the prefix at `D` (tails, B.D5). -/
def F4b (rk : RankRule) (M : Model) : Prop := ∃ Cf > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∃ Csf > 0, ∀ q : Par, q.Ok F t →
  ∀ μ m (D w : ℝ) (R : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), InI M F q D μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ D) →
  (∀ s, 3 / 2 * q.Df ≤ s → s ≤ w → AssertP rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s) → 1 ≤ w → R.OnLattice →
  (w ≤ R.L1 ∧ w ≤ R.L2 ∧ w ≤ R.len) → ((R.L1 : ℝ) ≤ 2 * D ∧ (R.L2 : ℝ) ≤ 2 * D ∧ R.len ≤ 2 * D) →
  er (cstar F.X.P₀ * w ^ F.ξ) ≤ H → B9 (prm M F q μ m) w H Hact → B10 (prm M F q μ m) w H b → WallOk R lam ext →
  upper (Zu M F q μ m D (gOf Hact) b ext R lam fun _ => 1) ((prm M F q μ m).p * R.vol + Cf * (1 + F.X.C₁) * sq3 b * R.vol +
    Csf * (1 + F.X.C₂) * (R.vol * w ^ (-1 + F.σ)))

/-! ## small facts -/
theorem SPrAll.left {t t' : Thr} {s₀ D : ℝ} (h : SPrAll rk M F q (t.sup t') s₀ D) : SPrAll rk M F q t s₀ D := ⟨h.1.left, h.2⟩
theorem SPrAll.right {t t' : Thr} {s₀ D : ℝ} (h : SPrAll rk M F q (t.sup t') s₀ D) : SPrAll rk M F q t' s₀ D := ⟨h.1.right, h.2⟩

theorem exps (hF : F.Ok) : 0 < F.σ ∧ F.σ < 1 ∧ 0 < F.ξ ∧ F.κs < F.ξ ∧ 0 < F.κs ∧ F.κs < F.σ := by
  have a := hF.x.g11; have g1 := hF.glt; have g2 := hF.g2; have g0 := hF.gpos
  have s0 : 0 < F.σ := a.1
  have xi : 0 < F.ξ := by unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]
  have g4 := a.2.1
  refine ⟨s0, by unfold Fix3.σ; unfold Fix3.γ at g0; linarith, xi, ?_, by unfold Fix3.κs; linarith, by unfold Fix3.κs; linarith⟩
  rw [div_lt_iff₀ xi] at g2; nlinarith

/-- local inputs of G.9 for **every** torus of side `d ≤ D`, also between `(1-c_gap)D` and `D`: only sides `≤ C_K d^{κ_s/ξ₁} ≤ d/2` are used -/
theorem hyp9v (hF : F.Ok) (hM : M.Ok) {t : Thr} {s₀ : ℝ} (CK : ℝ) : ∃ d0 : ℝ, ∀ q : Par, q.Ok F t → ∀ D, SPrAll rk M F q t s₀ D →
    ∀ (d J : ℕ), d0 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → Hyp9 rk M F q s₀ CK μ m d J := by
  obtain ⟨-, -, xi, kx, ks, -⟩ := exps hF
  have ex : F.κs / F.ξ < 1 := (div_lt_one xi).2 kx
  have T : ∀ᶠ d : ℝ in atTop, CK * d ^ (F.κs / F.ξ) ≤ d / 2 := by
    filter_upwards [(tendsto_rpow_atTop (show 0 < 1 - F.κs / F.ξ by linarith)).eventually_ge_atTop (2 * CK), eventually_gt_atTop 0] with d h1 h2
    have : 2 * CK * d ^ (F.κs / F.ξ) ≤ d := by
      calc 2 * CK * d ^ (F.κs / F.ξ) ≤ d ^ (1 - F.κs / F.ξ) * d ^ (F.κs / F.ξ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = d := by rw [← Real.rpow_add h2]; simp
    linarith
  obtain ⟨d0, h0⟩ := eventually_atTop.1 T
  refine ⟨max d0 1, fun q hq D hD d J hd hdD hT μ m hμ hs => ⟨hT, hμ, hs, fun s s1 s2 => ?_, hD.2.2 d μ m ?_ hμ hs⟩⟩
  · have a := h0 d ((le_max_left _ _).trans hd)
    have d1 := (le_max_right _ _).trans hd
    have s0 : 0 < s := by have := hq.Df.2; linarith
    have g := hF.x.gap.2.trans (min_le_right _ _)
    exact hD.2.1 s μ m s1 (by nlinarith) (InI.mono hF hM hq.e0.1 s0 (by linarith) hμ) hs
  · have := (le_max_right _ _).trans hd; linarith

/-- volumes in G.17: `d = l + k`, `(1-3e)D ≤ l ≤ (1-2e)D` -/
theorem vols {D L l k e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 20) (k0 : 0 ≤ k) (hL : |L - D| ≤ 128) (h1 : (1 - 3 * e) * D ≤ l) (h2 : l ≤ (1 - 2 * e) * D)
    (big : (512 + k) / e ≤ D) : D ^ 3 / 4 ≤ L ^ 2 * D ∧ L ^ 2 * D ≤ 4 * D ^ 3 ∧ L ^ 2 * D - l ^ 3 ≤ 10 * e * D ^ 3 ∧ (l + k) ^ 3 ≤ L ^ 2 * D ∧
      (l + k) ^ 3 - l ^ 3 ≤ 3 * k * D ^ 2 ∧ l + k ≤ (1 - e) * D ∧ D / 2 ≤ l ∧ 1 ≤ D ∧ 128 ≤ D := by
  rw [div_le_iff₀ e0] at big
  have D0 : 0 < D := by
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) (neg_nonpos.2 e0.le)]
  have big' : (512 + k) * 20 ≤ D := by nlinarith
  obtain ⟨u1, u2⟩ := abs_le.1 hL
  have l0 : D / 2 ≤ l := by nlinarith
  have lk : l + k ≤ D - 128 := by nlinarith
  have L0 : D - 128 ≤ L := by linarith
  have L1 : L ≤ D + 128 := by linarith
  have lk0 : 0 ≤ l + k := by linarith
  have Ls : (D - 128) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) L0 2
  have Lb : L ^ 2 ≤ (D + 128) ^ 2 := pow_le_pow_left₀ (by linarith) L1 2
  refine ⟨?_, ?_, ?_, ?_, ?_, by nlinarith, l0, by linarith, by linarith⟩
  · have : D ^ 2 / 4 ≤ (D - 128) ^ 2 := by nlinarith
    calc D ^ 3 / 4 = D ^ 2 / 4 * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (this.trans Ls) D0.le
  · have : (D + 128) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
    calc L ^ 2 * D ≤ 4 * D ^ 2 * D := mul_le_mul_of_nonneg_right (Lb.trans this) D0.le
      _ = _ := by ring
  · have a : (D + 128) ^ 2 ≤ (1 + e) * D ^ 2 := by nlinarith
    have b : (1 - 9 * e) * D ^ 3 ≤ l ^ 3 := by
      have c : ((1 - 3 * e) * D) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by nlinarith) h1 3
      have d : 1 - 9 * e ≤ (1 - 3 * e) ^ 3 := by nlinarith [sq_nonneg e, pow_pos e0 3]
      calc _ ≤ (1 - 3 * e) ^ 3 * D ^ 3 := mul_le_mul_of_nonneg_right d (by positivity)
        _ = ((1 - 3 * e) * D) ^ 3 := by ring
        _ ≤ _ := c
    have c : L ^ 2 * D ≤ (1 + e) * D ^ 2 * D := mul_le_mul_of_nonneg_right (Lb.trans a) D0.le
    nlinarith
  · calc (l + k) ^ 3 = (l + k) ^ 2 * (l + k) := by ring
      _ ≤ (D - 128) ^ 2 * D := mul_le_mul (pow_le_pow_left₀ lk0 lk 2) (by linarith) lk0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right Ls D0.le
  · have a : (l + k) ^ 3 - l ^ 3 ≤ 3 * k * (l + k) ^ 2 := by
      have : 0 ≤ k ^ 2 * (3 * l + 2 * k) := by have : 0 ≤ l := by linarith
                                               positivity
      nlinarith
    exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lk0 (by linarith) 2) (by positivity))

/-- (G30) from (B9) and `H ≥ ½c_*D^{ξ₁}`, for one `κ' ∈ (κ_s, ξ₁)` -/
theorem g30 (hF : F.Ok) : ∃ κ', F.κs < κ' ∧ ∃ D0 : ℝ, ∀ D, D0 ≤ D → ∀ (P : Params), P.δ = F.X.P₀.δ → ∀ H Hact : ℝ≥0∞,
    er (1 / 2 * cstar F.X.P₀ * D ^ F.ξ) ≤ H → B9 P D H Hact → G30 D κ' (gOf Hact) := by
  obtain ⟨s0, -, xi, kx, ks, -⟩ := exps hF
  have δ0 : 0 < F.X.P₀.δ := by unfold Params.δ; have : 0 < F.X.P₀.σ := s0; linarith
  have K0 : 0 < cstar F.X.P₀ := by unfold cstar; positivity
  refine ⟨(F.κs + F.ξ) / 2, by linarith, ?_⟩
  have e1 := (tendsto_rpow_atTop (show 0 < F.ξ - (F.κs + F.ξ) / 2 by linarith)).eventually_ge_atTop (4 / cstar F.X.P₀)
  have e2 := (tendsto_rpow_atTop δ0).eventually_ge_atTop 2
  obtain ⟨D0, h0⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_gt_atTop 0)))
  refine ⟨D0, fun D hD P hP H Hact hH hB => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h0 D hD
  unfold gOf G30
  by_cases ht : Hact = ⊤
  · left; rw [if_pos ht]
  right; rw [if_neg ht]
  refine ⟨Real.exp_pos _, Real.exp_le_exp.2 (neg_le_neg ?_)⟩
  have a : (1 : ℝ) / 2 ≤ 1 - D ^ (-P.δ) := by
    rw [hP, Real.rpow_neg h3.le]
    have : (D ^ F.X.P₀.δ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h2
    linarith
  have b : er (1 / 2 * (1 / 2 * cstar F.X.P₀ * D ^ F.ξ)) ≤ Hact :=
    (le_of_eq (ENNReal.ofReal_mul (by norm_num))).trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal a) hH).trans hB.1)
  have c := ENNReal.toReal_mono ht b
  rw [ENNReal.toReal_ofReal (by positivity)] at c
  refine le_trans ?_ c
  rw [div_le_iff₀ K0] at h1
  have : D ^ F.ξ = D ^ (F.ξ - (F.κs + F.ξ) / 2) * D ^ ((F.κs + F.ξ) / 2) := by rw [← Real.rpow_add h3]; ring_nf
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ D ^ ((F.κs + F.ξ) / 2) by positivity)]
theorem gOf_mem (H : ℝ≥0∞) : 0 ≤ gOf H ∧ gOf H ≤ 1 := by
  unfold gOf; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by simp)⟩

end FHGR
#print axioms FHGR.G14_split
#print axioms FHGR.hyp9v
#print axioms FHGR.vols
#print axioms FHGR.g30
