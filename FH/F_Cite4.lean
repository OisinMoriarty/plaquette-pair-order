/-
FH.F_Cite4: Theorem F.20 (l. 3857) with its citations applied. F.17 enters with all hypotheses checked; Theorem G.17 enters with the
hypothesis "the hypotheses of Theorem G.14" as a predicate `G14`, which the statement of F.20 does not supply (`hG`).
-/
import FH.F_Cite3
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-- Theorem G.17, (G35) (l. 2974). `G14` stands for "the hypotheses of Theorem G.14 at the sides `[(1-4e)D,(1-e)D]`": anchors, Theorem
G.9 (Part H, F.19 at the anchor) and Theorem G.5. It is a parameter because Part F never states it. -/
def Need_G_17 (rk : RankRule) (G14 : (ℕ → Case) → Prop) (Cper : ℝ) : Prop := ∀ Y : Fixd, FixOk Y → 8 * Cper ≤ Y.C₁ → ∀ c, Sq rk Y c → G14 c → ∀ᶠ n in atTop,
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (b : Fin 3 → ℝ), Q.IsCube → Q.s = (c n).D → er (1 / 2 * cstar (c n).P * (c n).D ^ (c n).P.ξ₁) ≤ (c n).H →
    B10 (c n).P (c n).D (c n).H b → Unrestr Q lam → ext.fits Q lam →
    upper (Zo (c n).P (c n).g b (c n).Φ ext Q lam) ((c n).P.p * Q.vol + Y.C₁ / 4 * n3 b ^ 2 * Q.vol + Y.C₂ / 4 * (c n).D ^ (2 + (c n).P.σ))

/-- the case with other prices, at another side -/
def Case.at (c : Case) (H Ha : ℝ≥0∞) (D : ℝ) : Case := { c with H := H, Hact := Ha, D := D }

open Classical in
/-- Core for l. 3861–3865, "By F.17 and Fubini … In total", without the bound on the core cube: if a random candidate of side `(1-8d)D` is
admitted with probability at least `3/4` under a free witness without restriction, then there is a cube `Q''` of side `(1-Ad)D` in `Q` such that
any bound `U` for the unmarked kernels of `Q''` over all walls gives `U` + the price of the frame for the mass. It stands for Fubini, Lemma B.6,
(B18) at `s < D`, Lemma B.9(2), the common cube, and P at prior sides on the frame. It contains no bound on `Q''`. -/
def Core_F20_cut (rk : RankRule) (X : Fixd) : Prop := ∃ A > 0, ∀ d cg, ∃ K₀, ∀ K ≥ K₀, ∀ C₀, let Y := X.re d cg K C₀; FixOk Y → A * d ≤ 1 / 4 →
  ∀ (c : ℕ → Case) (w : ℕ → Wit), Sq rk Y c → LargeH c → (∀ n, (w n).Ok rk (c n) 1 ∧ (w n).adm = false ∧ (∀ fl, (w n).ev fl = 1) ∧ B10 (c n).P (c n).D (c n).H (w n).b) →
  ∀ e > 0, ∀ᶠ n in atTop, ∀ r : RCand, r.u = (1 - 8 * d) * (c n).D → r.Ok (c n).P (c n).D d d (w n).Q →
    er (3 / 4) ≤ (w n).EE rk (c n) r (fun h Q' => if Admitted (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0) →
    ∃ Q'' : Box, Q''.IsCube ∧ Q''.s = (1 - A * d) * (c n).D ∧ ∀ U : ℝ,
      (∀ lam ext, Unrestr Q'' lam → ext.fits Q'' lam → upper (Zo (c n).P (c n).g (w n).b (c n).Φ ext Q'' lam) U) →
      upper ((w n).mass rk (c n) fun _ => 1) (U + (c n).P.p * ((w n).Q.vol - Q''.vol) + Y.C₁ * (A * d) * n3 (w n).b ^ 2 * (c n).D ^ 3 +
        (A * (1 + Y.C₂) * d ^ X.P₀.σ + e) * (c n).D ^ (2 + X.P₀.σ))

theorem Sq.at {c : ℕ → Case} (hX : FixOk X) (h : Sq rk X c) {H Ha : ℕ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hr : ∀ n, B9 (c n).P (t * (c n).D) (H n) (Ha n)) (hp : ∀ n, H n ≠ 0) (hD : ∀ n, 0 ≤ (c n).D) : Sq rk X fun n => (c n).at (H n) (Ha n) (t * (c n).D) := by
  have hg : 0 ≤ 1 - X.cgap := by linarith [hX.gap.2.trans (min_le_right _ _)]
  have hle : ∀ n s, s ≤ (1 - X.cgap) * (t * (c n).D) → s ≤ (1 - X.cgap) * (c n).D := fun n s hs =>
    hs.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hD n) ht1) hg)
  exact ⟨h.top.const_mul_atTop ht, fun n => ⟨(h.pri n).same, (h.pri n).std, (h.pri n).par, (h.pri n).c11, fun s a b => (h.pri n).F s a (hle n s b),
    fun s a b => (h.pri n).P s a (hle n s b), fun s a b => (h.pri n).L s a (hle n s b), fun s a b => (h.pri n).d4 s a (hle n s b)⟩, hr, hp⟩

/-- the rates and field conditions widen on smaller sides -/
theorem B9_mono {P : Params} (hδ : 0 ≤ P.δ) {s D : ℝ} (hs : 0 < s) (h : s ≤ D) {H Ha : ℝ≥0∞} (hb : B9 P D H Ha) : B9 P s H Ha :=
  ⟨le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [Real.rpow_le_rpow_of_nonpos hs h (by linarith : -P.δ ≤ 0)])) le_rfl) hb.1, hb.2⟩
theorem amp_anti {P : Params} (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) {s D : ℝ} (hs : 0 < s) (h : s ≤ D) (H : ℝ≥0∞) : amp P H D ≤ amp P H s :=
  max_le_max (Real.rpow_le_rpow_of_nonpos hs h (by linarith)) (min_le_min (Real.rpow_le_rpow_of_nonpos hs h (by linarith)) le_rfl)
theorem B10_mono {P : Params} (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) (hδ : 0 ≤ P.δ) {s D : ℝ} (hs : 0 < s) (h : s ≤ D) {H : ℝ≥0∞} {b : Fin 3 → ℝ}
    (hb : B10 P D H b) : B10 P s H b :=
  le_trans hb (min_le_min (Real.rpow_le_rpow_of_nonpos hs h (by linarith)) (mul_le_mul (Real.rpow_le_rpow_of_nonpos hs h (by linarith))
    (amp_anti hγ hθ hs h H) (amp_pos _ _ (hs.trans_le h)).le (Real.rpow_nonneg hs.le _)))

/-! ## The random candidate of the proof -/
theorem rndR_near (o : ℤ) (up : Bool) (y : ℝ) : |(rndR o up y : ℝ) - y| ≤ 256 := by
  unfold rndR
  have h1 := Int.le_ceil ((y - o) / b₀); have h2 := Int.ceil_lt_add_one ((y - o) / b₀)
  have h3 := Int.floor_le ((y - o) / b₀)
  norm_num [b₀] at h1 h2 h3
  have h4 : (y - o) / 256 < ⌊(y - o) / 256⌋ + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  cases up <;> norm_num [b₀] <;> constructor <;> linarith
theorem Lof_near {u : ℝ} (hu : 0 ≤ u) : |(Lof u : ℝ) - u| ≤ 128 := by
  unfold Lof
  have h1 := Nat.floor_le (show 0 ≤ u / b₀ + 1 / 2 by positivity); have h2 := Nat.lt_floor_add_one (u / b₀ + 1 / 2)
  norm_num [b₀] at h1 h2
  rw [abs_le]; norm_num [b₀]; constructor <;> linarith

open Classical in
/-- centre of `Q`, side `(1-8d)D`, the phase of `Q`, shifts `d·u` -/
def midCand (Q : Box) (d : ℝ) : RCand := ⟨(Q.x1 + Q.L1 / 2, Q.x2 + Q.L2 / 2, Q.t0 + Q.len / 2), (1 - 8 * d) * Q.s, fun ph => if ph = Q.ph then 1 else 0, d⟩
theorem midCand_ok {P : Params} {Q : Box} {d : ℝ} (hQ : Q.IsCube) (hd : 0 < d) (hd2 : d ≤ 1 / 20) (hK : 256 ≤ P.K) (hD : 200 / d ≤ Q.s) :
    (midCand Q d).Ok P Q.s d d Q := by
  classical
  have hD' : 200 ≤ d * Q.s := by rwa [div_le_iff₀ hd, mul_comm] at hD
  have hs : 0 < Q.s := lt_of_lt_of_le (by positivity) hD
  have hu : 0 < (1 - 8 * d) * Q.s := mul_pos (by linarith) hs
  have hK' : (256 : ℝ) ≤ P.K := by exact_mod_cast hK
  refine ⟨?_, ?_, ?_, le_rfl, by change d ≤ 1 / 8; linarith, ?_⟩
  · change Q.s / (2 * P.K ^ 2) ≤ (1 - 8 * d) * Q.s
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (1 - 8 * d) * (2 * (P.K : ℝ) ^ 2) := by nlinarith
    nlinarith
  · change (1 - 8 * d) * Q.s ≤ Q.s; nlinarith
  · simp [midCand]
  · intro ph v _ hv y hy
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hv
    simp only [midCand] at a1 a2 a3 a4 a5 a6
    have hdu : d * ((1 - 8 * d) * Q.s) ≤ d * Q.s := by gcongr; nlinarith
    have hL := abs_le.1 (Lof_near hu.le)
    have hq := abs_le.1 hQ.2.2.1; norm_num [b₀] at hq
    have hq2 : (Q.L2 : ℝ) = Q.L1 := by rw [hQ.2.1]
    have hlen := hQ.2.2.2
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hy
    simp only [midCand, cand, Box.t1, if_pos hu] at b1 b2 b3 b4 b5 b6
    have r1 := abs_le.1 (rndR_near ph.o.1 ph.up1 (Q.x1 + Q.L1 / 2 + 1 / 2 + v.1 - Lof ((1 - 8 * d) * Q.s) / 2))
    have r2 := abs_le.1 (rndR_near ph.o.2 ph.up2 (Q.x2 + Q.L2 / 2 + 1 / 2 + v.2.1 - Lof ((1 - 8 * d) * Q.s) / 2))
    intro z hz
    obtain ⟨c1, c2, c3⟩ := hz
    rw [abs_le] at c1 c2 c3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (unfold Box.t1; linarith) | linarith

/-- volumes of the two cubes -/
theorem vol_two {Q Q'' : Box} (h : Q.IsCube) (h' : Q''.IsCube) {D s : ℝ} (hQ : Q.s = D) (hs : Q''.s = s) (h0 : 0 < s) (hl : s ≤ D) (hD : 2000 ≤ D) :
    Q''.vol ≤ 5 / 4 * D ^ 3 ∧ 4 / 5 * D ^ 3 ≤ Q.vol := by
  have hDp : 0 < D := by linarith
  constructor
  · have := (abs_le.1 h'.2.2.1).2; norm_num [b₀] at this
    have e : (Q''.L1 : ℝ) ≤ 11 / 10 * D := by rw [hs] at this; linarith
    unfold Box.vol; rw [← h'.2.1, h'.2.2.2, hs]
    calc (Q''.L1 : ℝ) * Q''.L1 * s ≤ 11 / 10 * D * (11 / 10 * D) * D := by gcongr
      _ ≤ _ := by nlinarith [pow_pos hDp 3]
  · have := (abs_le.1 h.2.2.1).1; norm_num [b₀] at this
    have e : 9 / 10 * D ≤ (Q.L1 : ℝ) := by rw [hQ] at this; linarith
    unfold Box.vol; rw [← h.2.1, h.2.2.2, hQ]
    calc _ ≤ 9 / 10 * D * (9 / 10 * D) * D := by nlinarith [pow_pos hDp 3]
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
/-- Theorem F.20 from F.17, G.17 and the core. `hC` is the choice `C₁ ≥ 8C_per` of 0.8. `hG` cannot be discharged from S-prior. -/
theorem F_20_cite {Cper : ℝ} (h17 : ∀ Y : Fixd, FixOk Y → F_17c rk Y) (G14 : (ℕ → Case) → Prop) (hG17 : Need_G_17 rk G14 Cper) (hC : 8 * Cper ≤ X.C₁)
    (hcut : Core_F20_cut rk X) (hG : ∀ Y c, Sq rk Y c → G14 c) (hσ0 : 0 < X.P₀.σ) : F_20 rk X := by
  obtain ⟨A, hA, hcut⟩ := hcut
  refine ⟨min (1 / 20) (min (1 / (4 * A)) ((1 / (8 * A)) ^ (1 / X.P₀.σ))), by positivity, fun d hd hdm cg => ?_⟩
  have hd1 : d ≤ 1 / 20 := hdm.trans (min_le_left _ _)
  have hd2 : A * d ≤ 1 / 4 := by
    have := hdm.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hd3 : A * d ^ X.P₀.σ ≤ 1 / 8 := by
    have h1 := Real.rpow_le_rpow hd.le (hdm.trans ((min_le_right _ _).trans (min_le_right _ _))) hσ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ0.ne', Real.rpow_one, le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨K₀, hcut⟩ := hcut d cg
  refine ⟨K₀, fun K hK => ⟨0, fun C₀ _ hY c hc => ev_of_sub fun s hs hf => ?_⟩⟩
  have hcut := hcut K hK C₀ hY hd2
  set Y := X.re d cg K C₀ with hYdef
  have hYσ : Y.P₀.σ = X.P₀.σ := rfl
  have g := hY.g11
  have hγ : 0 ≤ Y.P₀.γ := by linarith [hY.g12.2.2, θ_pos hY]
  have hθ := θ_pos hY
  have hδ : 0 < Y.P₀.δ := by unfold Params.δ; linarith [g.1]
  -- a sequence of failures
  simp only [AssertP, not_forall] at hf
  choose Q H Ha b lam ext G Fl hQ hQs hH hB9 hB10 hun hfit hgr hch hfl hbad using hf
  have hcs := hc.sub hs
  have hDpos : ∀ᶠ n in atTop, (0 : ℝ) < (c (s n)).D := hcs.top.eventually_gt_atTop 0
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hDpos
  have hH0 : ∀ n ≥ n₀, H n ≠ 0 := fun n hn e => by
    have := hH n; rw [e, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (mul_pos (cstar_pos _) (Real.rpow_pos_of_pos (hn₀ n hn) _)))
  -- limit of `λ`
  obtain ⟨ℓ, -, s2, hs2, hℓ⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((c (s (n + n₀))).at (H (n + n₀)) (Ha (n + n₀)) (c (s (n + n₀))).D).lam) (fun _ => Set.mem_univ _)
  let i : ℕ → ℕ := fun n => s2 n + n₀
  have hi : StrictMono i := fun a b h => Nat.add_lt_add_right (hs2 h) n₀
  have hin : ∀ n, n₀ ≤ i n := fun n => Nat.le_add_left _ _
  have hcb := hc.sub (hs.comp hi)
  let c' : ℕ → Case := fun n => (c (s (i n))).at (H (i n)) (Ha (i n)) (1 * (c (s (i n))).D)
  have hc'0 : ∀ n, c' n = (c (s (i n))).at (H (i n)) (Ha (i n)) (c (s (i n))).D := fun n => by simp only [c', one_mul]
  have hD0 : ∀ n, 0 < (c (s (i n))).D := fun n => hn₀ _ (hin n)
  have hc' : Sq rk Y c' := Sq.at hY hcb one_pos le_rfl (fun n => by rw [one_mul]; exact hB9 _) (fun n => hH0 _ (hin n)) fun n => (hD0 n).le
  have hR : LargeH c' := fun n => by rw [hc'0]; exact hH _
  let w : ℕ → Wit := fun n => ⟨Q (i n), lam (i n), ext (i n), G (i n), Fl (i n), b (i n), fun _ => 1, 0, false⟩
  have hD' : ∀ n, (c' n).D = (c (s (i n))).D := fun n => by rw [hc'0]; rfl
  have hP : ∀ n, SameP Y.P₀ (c (s (i n))).P := fun n => (hcb.pri n).same
  -- failure: the mass is large
  have hbad' : ∀ n, ¬ upper ((w n).mass rk (c' n) fun _ => 1) ((c' n).P.p * (Q (i n)).vol + Y.C₁ * n3 (b (i n)) ^ 2 * (Q (i n)).vol + Y.C₂ * (c' n).D ^ (2 + (c' n).P.σ)) := by
    intro n h; apply hbad (i n)
    rw [hc'0] at h
    simpa [Wit.mass, w, Case.at, Case.g] using h
  have ha1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ (c' n).D := hc'.top.eventually_ge_atTop 1
  -- restrict to `D ≥ 1`
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ha1
  have hb : ∀ n ≥ n₁, n3 (b (i n)) ^ 2 * (c' n).D ^ 3 ≤ (c' n).D ^ (-(2 * Y.P₀.δ)) * (c' n).T ∧ n3 (b (i n)) ≤ 1 * (c' n).a := by
    intro n hn
    have h1 := hn₁ n hn
    have h0 : 0 < (c' n).D := by linarith
    have hB : n3 (b (i n)) ≤ (c' n).D ^ (-Y.P₀.δ) * (c' n).a := by
      have := (hB10 (i n)).trans (min_le_right _ _)
      rw [same_δ (hP n)] at this; rw [hc'0]; exact this
    have hn0 : 0 ≤ n3 (b (i n)) := Real.sqrt_nonneg _
    have ha0 : 0 < (c' n).a := amp_pos _ _ h0
    refine ⟨?_, hB.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)) ha0.le)⟩
    have := pow_le_pow_left₀ hn0 hB 2
    calc _ ≤ ((c' n).D ^ (-Y.P₀.δ) * (c' n).a) ^ 2 * (c' n).D ^ 3 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((c' n).D ^ (-Y.P₀.δ)) 2, ← Real.rpow_mul h0.le]
        unfold Case.T TT Case.a
        rw [show -Y.P₀.δ * ((2 : ℕ) : ℝ) = -(2 * Y.P₀.δ) by push_cast; ring]; ring
  have hTge : ∀ n ≥ n₁, (c' n).D ^ (3 - 2 * Y.P₀.γ) ≤ (c' n).T := by
    intro n hn
    obtain ⟨a, b⟩ := TT_mono_top (c' n).P (by rw [(hc'.pri n).same.2.2.2.2.2.1]; exact hY.g12.1) (c' n).H (by linarith [hn₁ n hn] : 0 < (c' n).D)
    rw [b, (hc'.pri n).same.2.1] at a; exact a
  have hAle : ∀ n ≥ n₁, (w n).A (c' n) 0 ≤ (c' n).D ^ (-(2 * Y.P₀.δ)) * (c' n).T + (c' n).D ^ (2 + Y.P₀.σ) := by
    intro n hn
    have := (hb n hn).1
    unfold Wit.A
    rw [(hc'.pri n).same.2.2.1]
    simp only [w, max_self]; linarith
  have hshift : StrictMono fun n : ℕ => n + n₁ := fun a b h => Nat.add_lt_add_right h n₁
  have hOk : ∀ n ≥ n₁, (w n).Ok rk (c' n) 1 := by
    intro n hn
    refine ⟨⟨hQ _, by rw [hD']; exact hQs _⟩, (hb n hn).2, hgr _, ?_, ?_, hfit _, fun _ => le_rfl, hun _, ?_⟩
    · rw [hc'0]; exact hch _
    · rw [hc'0]; exact hfl _
    · have h1 := not_le.1 (hbad' n)
      simp only [w, Bool.false_eq_true, if_false, add_zero]
      refine le_trans ?_ h1.le
      apply EReal.coe_le_coe_iff.2
      have h2 : 0 ≤ Y.C₁ * n3 (b (i n)) ^ 2 * (Q (i n)).vol := by
        have := hY.pos.2.2.2.1; have := (Q (i n)).hlen; unfold Box.vol; positivity
      have h3 : 0 ≤ Y.C₂ * (c' n).D ^ (2 + (c' n).P.σ) := mul_nonneg (by linarith [hY.pos.2.2.2.2.1]) (Real.rpow_nonneg (by linarith [hn₁ n hn]) _)
      simp only [sub_zero]; linarith
  have hW : WSq rk Y 1 2 1 ℓ (c' ∘ fun n => n + n₁) (w ∘ fun n => n + n₁) fun _ => 0 := by
    refine ⟨hc'.sub hshift, fun n => hR _, fun n => hOk _ (Nat.le_add_left _ _), ?_, .inl fun n => ⟨rfl, .inl rfl⟩, fun n => ?_⟩
    · have := hℓ.comp hshift.tendsto_atTop
      refine this.congr fun n => ?_
      simp only [Function.comp, hc'0]; rfl
    · have hn := Nat.le_add_left n₁ n
      have h1 := hn₁ _ hn
      have hT := hTge _ hn
      have h2 : (c' (n + n₁)).D ^ (2 + Y.P₀.σ) ≤ (c' (n + n₁)).T :=
        le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [g.1, g.2.1])) hT
      have hT0 : 0 ≤ (c' (n + n₁)).T := le_trans (Real.rpow_nonneg (by linarith) _) hT
      have h3 := mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith : -(2 * Y.P₀.δ) ≤ 0)) hT0
      have := hAle _ hn
      simp only [Function.comp]; linarith
  -- `A = o(T)`
  have hAo : Tendsto (fun n => ((w ∘ fun n => n + n₁) n).A ((c' ∘ fun n => n + n₁) n) 0 / ((c' ∘ fun n => n + n₁) n).T) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (c' (n + n₁)).D ^ (-(2 * Y.P₀.δ)) + (c' (n + n₁)).D ^ (-(1 - 2 * Y.P₀.γ - Y.P₀.σ))) atTop (𝓝 0) := by
      have hd' := (hc'.sub hshift).top
      have := ((tendsto_rpow_neg_atTop (show 0 < 2 * Y.P₀.δ by linarith)).comp hd').add ((tendsto_rpow_neg_atTop (show 0 < 1 - 2 * Y.P₀.γ - Y.P₀.σ by linarith [g.1, g.2.1])).comp hd')
      simpa using this
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hu
    · have h1 := hn₁ _ (Nat.le_add_left n₁ n)
      have h0 : 0 ≤ (c' (n + n₁)).D := by linarith
      have hT0 : 0 ≤ (c' (n + n₁)).T := by unfold Case.T TT; positivity
      simp only [Function.comp, Wit.A]; positivity
    · have hn := Nat.le_add_left n₁ n
      have h0 : 0 < (c' (n + n₁)).D := by linarith [hn₁ _ hn]
      have hT := hTge _ hn
      have hT0 : 0 < (c' (n + n₁)).T := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hT
      simp only [Function.comp]
      rw [div_le_iff₀ hT0, add_mul]
      refine (hAle _ hn).trans (add_le_add le_rfl ?_)
      calc _ = (c' (n + n₁)).D ^ (-(1 - 2 * Y.P₀.γ - Y.P₀.σ)) * (c' (n + n₁)).D ^ (3 - 2 * Y.P₀.γ) := by rw [← Real.rpow_add h0]; congr 1; ring
        _ ≤ _ := by gcongr
  have k17 := h17 Y hY 1 2 d d hd hd 1 one_pos ℓ _ _ _ hW hAo (1 / 10) (by norm_num)
  have kcut := hcut _ _ (hc'.sub hshift) (fun n => hR _) (fun n => ⟨hOk _ (Nat.le_add_left _ _), rfl, fun _ => rfl, by
    have := hB10 (i (n + n₁)); simp only [Function.comp, hc'0]; exact this⟩) (1 / 4) (by norm_num)
  -- Theorem G.17 at the side `(1-Ad)D`
  have ht0 : 0 < 1 - A * d := by linarith
  have ht1 : 1 - A * d ≤ 1 := by have := mul_pos hA hd; linarith
  have hlow : ∀ n, 0 < (1 - A * d) * (c' n).D ∧ (1 - A * d) * (c' n).D ≤ (c' n).D := fun n => by
    have : 0 < (c' n).D := by rw [hD']; exact hD0 n
    exact ⟨mul_pos ht0 this, mul_le_of_le_one_left this.le ht1⟩
  have hδ' : ∀ n, 0 ≤ (c' n).P.δ := fun n => by rw [same_δ (hc'.pri n).same]; exact hδ.le
  have hSq'' : Sq rk Y fun n => (c' n).at (c' n).H (c' n).Hact ((1 - A * d) * (c' n).D) :=
    Sq.at hY hc' ht0 ht1 (fun n => B9_mono (hδ' n) (hlow n).1 (hlow n).2 (hc'.rate n)) hc'.pos fun n => by rw [hD']; exact (hD0 n).le
  have k := hG17 Y hY hC _ hSq'' (hG _ _ hSq'')
  obtain ⟨n, h1, h2, h3, h4⟩ := (k17.and (kcut.and ((hshift.tendsto_atTop.eventually k).and
    ((hc'.sub hshift).top.eventually_ge_atTop (max (2000 / (1 - A * d)) (200 / d)))))).exists
  set m := n + n₁
  have h4 : max (2000 / (1 - A * d)) (200 / d) ≤ (c' m).D := h4
  have hQm : (Q (i m)).s = (c' m).D := by rw [hD']; exact hQs _
  have hK256 : 256 ≤ (c' m).P.K := by rw [(hc'.pri m).same.2.2.2.2.2.2.2.2.2]; exact hY.kk.2.1
  have hro := midCand_ok (P := (c' m).P) (hQ (i m)) hd hd1 hK256 (by rw [hQm]; exact (le_max_right _ _).trans h4)
  rw [hQm] at hro
  have hadm := (h1 (midCand (Q (i m)) d) hro).2
  obtain ⟨Q'', hq1, hq2, hU⟩ := h2 (midCand (Q (i m)) d) (by simp only [midCand, hQm]; rfl) hro (le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) hadm)
  have hPm := (hc'.pri m).same
  have hD2000 : 2000 ≤ (1 - A * d) * (c' m).D := by
    have := (le_max_left _ _).trans h4; rwa [div_le_iff₀ ht0, mul_comm] at this
  obtain ⟨hl1, hl2⟩ := hlow m
  have fin := hU _ fun lam ext hl he => h3 Q'' lam ext (b (i m)) hq1 hq2 (by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hR m)
      change 1 / 2 * cstar (c' m).P * ((1 - A * d) * (c' m).D) ^ (c' m).P.ξ₁ ≤ _
      have hξ : 0 ≤ (c' m).P.ξ₁ := by rw [same_ξ hPm]; exact (ξ_pos hY).le
      have := Real.rpow_le_rpow hl1.le hl2 hξ
      have c0 := cstar_pos (c' m).P
      have : 1 / 2 * cstar (c' m).P * ((1 - A * d) * (c' m).D) ^ (c' m).P.ξ₁ ≤ 1 / 2 * cstar (c' m).P * (c' m).D ^ (c' m).P.ξ₁ := by gcongr
      have := mul_pos c0 (Real.rpow_pos_of_pos (hl1.trans_le hl2) (c' m).P.ξ₁)
      linarith)
    (B10_mono (by rw [hPm.2.1]; exact hγ) (by rw [hPm.2.2.2.2.1]; exact hθ.le) (hδ' m) hl1 hl2
      (by have := hB10 (i m); rw [hc'0]; exact this)) hl he
  apply hbad' m
  refine le_trans fin (EReal.coe_le_coe_iff.2 ?_)
  change (c' m).P.p * Q''.vol + Y.C₁ / 4 * n3 (b (i m)) ^ 2 * Q''.vol + Y.C₂ / 4 * ((1 - A * d) * (c' m).D) ^ (2 + (c' m).P.σ) +
    (c' m).P.p * ((Q (i m)).vol - Q''.vol) + Y.C₁ * (A * d) * n3 (b (i m)) ^ 2 * (c' m).D ^ 3 +
    (A * (1 + Y.C₂) * d ^ X.P₀.σ + 1 / 4) * (c' m).D ^ (2 + X.P₀.σ) ≤ _
  rw [hPm.2.2.1, hYσ]
  set D := (c' m).D
  have hDp : 0 < D := hl1.trans_le hl2
  have hD2 : 2000 ≤ D := hD2000.trans hl2
  set y := D ^ (2 + X.P₀.σ)
  have hy : 0 < y := Real.rpow_pos_of_pos hDp _
  have p1 : ((1 - A * d) * D) ^ (2 + X.P₀.σ) ≤ y := Real.rpow_le_rpow hl1.le hl2 (by linarith)
  set β := n3 (b (i m)) ^ 2
  have hβ : 0 ≤ β := sq_nonneg _
  -- volumes
  obtain ⟨v1, v2⟩ := vol_two (hQ (i m)) hq1 hQm hq2 hl1 hl2 hD2
  have hC1 : 0 < Y.C₁ := hY.pos.2.2.2.1
  have hC2 : 1 ≤ Y.C₂ := hY.pos.2.2.2.2.1
  have q1 : Y.C₁ / 4 * β * Q''.vol + Y.C₁ * (A * d) * β * D ^ 3 ≤ Y.C₁ * β * (Q (i m)).vol := by
    have hcb0 : 0 ≤ Y.C₁ * β := by positivity
    have : 1 / 4 * Q''.vol + A * d * D ^ 3 ≤ (Q (i m)).vol := by
      have := mul_le_mul_of_nonneg_right hd2 (pow_pos hDp 3).le; have := pow_pos hDp 3; linarith
    calc _ = Y.C₁ * β * (1 / 4 * Q''.vol + A * d * D ^ 3) := by ring
      _ ≤ _ := by gcongr
  have q2 : Y.C₂ / 4 * ((1 - A * d) * D) ^ (2 + X.P₀.σ) + (A * (1 + Y.C₂) * d ^ X.P₀.σ + 1 / 4) * y ≤ Y.C₂ * y := by
    have t1 : Y.C₂ / 4 * ((1 - A * d) * D) ^ (2 + X.P₀.σ) ≤ Y.C₂ / 4 * y := by gcongr
    have t2 : A * (1 + Y.C₂) * d ^ X.P₀.σ ≤ 1 / 8 * (1 + Y.C₂) := by
      calc _ = A * d ^ X.P₀.σ * (1 + Y.C₂) := by ring
        _ ≤ _ := by gcongr
    have t3 : (A * (1 + Y.C₂) * d ^ X.P₀.σ + 1 / 4) * y ≤ (1 / 8 * (1 + Y.C₂) + 1 / 4) * y := by gcongr
    nlinarith
  linarith

#print axioms F_20_cite
end FH
