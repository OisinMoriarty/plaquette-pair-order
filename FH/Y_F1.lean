/-
FH.Y_F1: Lemma F.1 and Theorem F.22 with a threshold for `D_f` in the frame (`Core_F1_frame`). The proofs are those of FH.U_F1, FH.U_F22, FH.U_T3.
No axioms, no `sorry`.
-/
import FH.U_T3
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U.Y
open FH
variable {rk : RankRule} {X : Fixd}

/-- Core for l. 3582, "Take at both ends one word `w` … So it is admitted at `H = ∞`": there are one word `w`, even on the elementary
tiles, and a near-cube `Q''` (`Q'` with its time faces moved by at most `2η`) on which the record without incidences is in the class
𝒜(1) at `H = ∞` and has normalised fluxes tending to `0`; the move costs at most `C D²`, and so does the volume. It assumes no bound
on a kernel CORRECTED: `D_f` above a threshold (0.8, item 4), as in all other statements of Part F. except the comparison of `Q'` and `Q''` ("a history of weight at least `e^{-Cε₀D²}`"). -/
def Core_F1_frame (k₀ : ℝ) (rk : RankRule) (X : Fixd) : Prop := ∃ Df0 : ℝ, ∃ C > 0, ∀ c, Sqv rk X Df0 c → ∀ Q : ℕ → Box,
  (∀ n, (Q n).IsCube ∧ (Q n).s = (c n).D) → ∃ (R : ℕ → Box) (w : ℕ → Word) (n₀ : ℕ), (∀ n ≥ n₀, (R n).IsNearCube k₀ ∧ (R n).s = (c n).D ∧
    ClassA (c n).P 1 1 (R n) (bare (w n) (w n)) ∧ EvenT (c n).P (Q n) (w n) ∧ |(R n).vol - (Q n).vol| ≤ C * (c n).D ^ 2 ∧
    ∀ x : ℝ, lower x (Zo (c n).P 0 0 (c n).Φ .open_ (R n) (bare (w n) (w n))) →
      lower (x - C * (c n).D ^ 2) (Zo (c n).P 0 0 (c n).Φ .open_ (inner (c n).P (Q n)) (bare (w n) (w n)))) ∧
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) R (fun n => bare (w n) (w n)) fun _ => 0
/-- `FH.U.F_1b` with a threshold for `D_f` -/
def F_1b (rk : RankRule) (X : Fixd) (kmax cq Cq : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c, Sqv rk X Df0 c → LargeH c → AtDs kmax cq Cq c → Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ e > 0,
  ∀ᶠ n in atTop, LowerCase (c n) e
/-- `FH.U.F_1a` with a threshold for `D_f`, which may depend on `kmax`, `X` -/
def F_1a (rk : RankRule) (X : Fixd) (kmax cq Cq C : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c, Sqv rk X Df0 c → LargeH c → AtDs kmax cq Cq c → ∀ᶠ n in atTop, LowerCase (c n) C
theorem sqvSub {Df0 : ℝ} {c : ℕ → Case} (h : Sqv rk X Df0 c) {t : ℕ → ℕ} (ht : StrictMono t) : Sqv rk X Df0 (c ∘ t) := ⟨h.old.sub ht, fun n => h.pri _⟩
/-- The band: loss `o(T)` (l. 3582). -/
theorem F_1_band (hX : FixOk X) {cq Cq kmax kf : ℝ} (hkf : kf ≤ kmax) (h15 : Need_E_15_1) (h12 : Need_B_12 X) (hfr : Core_F1_frame kf rk X) :
    ∃ Df0 : ℝ, ∀ c, Sqv rk X Df0 c → AtDs kmax cq Cq c → (∀ n, Screened (c n).P (c n).H (c n).D) → ∀ e > 0, ∀ᶠ n in atTop, LowerCase (c n) e := by
  obtain ⟨K₁, hK₁, h15⟩ := h15
  obtain ⟨Cb, hCb, sb, h12⟩ := h12
  obtain ⟨Df0, Cf, hCf, hfr⟩ := hfr
  refine ⟨Df0, fun c hcv => ?_⟩
  have hc := hcv.old
  intro hD hscr e he
  refine ev_of_sub fun s0 hs0 hfail => ?_
  simp only [LowerCase, not_forall] at hfail
  choose Q W ext hQ hQs hadm hfit hbad using hfail
  obtain ⟨s2, hs2, q, hq, hD'⟩ := hD.top hs0
  have hsq := hc.sub (hs0.comp hs2)
  obtain ⟨R, w, n₀, hR, hfl⟩ := hfr _ (sqvSub hcv (hs0.comp hs2)) (fun n => Q (s2 n)) fun n => ⟨hQ _, hQs _⟩
  have hs4 : StrictMono fun n : ℕ => n + n₀ := fun a b h => Nat.add_lt_add_right h n₀
  obtain ⟨d17, -, -⟩ := hD' _ hs4
  have hz : Cost q ⊤ (fun _ => 0) < er (e / 7) :=
    (h15 q cq Cq hq (fun _ => 0) 0 le_rfl (fun _ _ _ _ _ _ => by simp) (fun f _ => ⟨0, zero_pair f, by simp⟩) ⊤).trans_lt (by simp; positivity)
  have r := d17 1 1 kf (fun n => R (n + n₀)) (fun n => bare (w (n + n₀)) (w (n + n₀))) (fun _ => .open_) (fun _ => 0) hkf
    (fun n => ⟨(hR _ (Nat.le_add_left _ _)).1, (hR _ (Nat.le_add_left _ _)).2.1, (hR _ (Nat.le_add_left _ _)).2.2.1, fun a h => by simp [bare] at h, trivial⟩)
    (fun f j k1 k2 h1 h2 => (hfl f j k1 k2 h1 h2).comp (tendsto_add_atTop_nat n₀)) (fun _ _ _ _ _ _ => by simp) (fun J => by simp)
    (by simp [FluxSys.tot]) _ hz
  have hpD := (hsq.sub hs4).top
  obtain ⟨n, hn, hDb, herr, hD1⟩ := (r.and ((hpD.eventually_ge_atTop sb).and ((hpD.eventually
    (band_err hX Cb (Cf + (X.pst + X.Cst) * Cf) (show 0 < e / 7 by positivity))).and (hpD.eventually_ge_atTop 1)))).exists
  let m := s0 (s2 (n + n₀))
  obtain ⟨-, r2, r3, r4, r5, r6⟩ := hR (n + n₀) (by omega)
  have hpr := hc.pri m
  have hP : SameP X.P₀ (c m).P := hpr.same
  have hD0 : (0 : ℝ) < (c m).D := zero_lt_one.trans_le hD1
  have hsc : (c m).H ≤ er ((c m).D ^ (c m).P.ξ₁) := hscr m
  have hHa : (c m).Hact.toReal ≤ (c m).D ^ (c m).P.ξ₁ := ENNReal.toReal_le_of_le_ofReal (by positivity) ((hc.rate m).2.trans hsc)
  have herr := herr (c m).P (c m).Hact hP hHa
  have hp1 : 0 < (c m).P.p₁ := by rw [hP.2.2.2.2.2.1]; exact hX.g12.1
  have hTge := T_screened hp1 (hc.pos m) hD0 (hscr m)
  have hq2 := hQs (s2 (n + n₀))
  have had := hadm (s2 (n + n₀))
  have hpb : |(c m).P.p| ≤ X.pst + X.Cst := by
    have h1 : |(c m).P.p - X.pst| ≤ X.Cst * (c m).P.ε₀ := hpr.std.2.2
    have h2 : (c m).P.ε₀ ≤ 1 := hpr.c11.small
    have h3 : 0 < X.Cst := hX.pos.2.2.2.2.2.2.2.1
    have h4 : 0 < X.pst := hX.pos.2.2.2.2.2.2.2.2
    have h5 := abs_le.1 (h1.trans (by nlinarith : _ ≤ X.Cst))
    rw [abs_le]; constructor <;> linarith
  apply hbad (s2 (n + n₀))
  have st1 := r6 _ hn
  have st2 : lower _ (Zo (c m).P (gOf (c m).Hact) 0 (c m).Φ .open_ (inner (c m).P (Q (s2 (n + n₀)))) (bare (w (n + n₀)) (w (n + n₀)))) :=
    le_trans st1 (logZ_mono (Zo_mono _ (gOf_nonneg _) _ _ _ _ _))
  have st3 := h12 (c m).P (c m).Φ (Q (s2 (n + n₀))) (c m).H (c m).Hact (W (s2 (n + n₀))) (ext (s2 (n + n₀))) _ _ hP hpr.par.2.2.2.1 hpr.std.1 hpr.c11
    (hQ _) (by rw [hq2]; exact hDb) (hc.pos m) (by rw [hq2]; exact hscr m) (hc.rate m).2 ⟨had.1.1, had.1.2.1, had.2⟩
    ⟨had.1.2.2.1, had.1.2.2.2.1, had.1.2.2.2.2.1, had.1.2.2.2.2.2.1⟩ (hfit _) r4 r4 _ st2
  refine le_trans ?_ (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
  refine lower_mono ?_ st3
  rw [hq2]
  change (c m).P.p * (Q (s2 (n + n₀))).vol - e * (c m).T ≤ (c m).P.p * (R (n + n₀)).vol - e / 7 * TT (c m).P ⊤ (c m).D - Cf * (c m).D ^ 2 - Cb * br12 (c m).P (c m).Hact (c m).D
  rw [(TT_mono_top (c m).P hp1 ⊤ hD0).2]
  have hv : (c m).P.p * (Q (s2 (n + n₀))).vol - (c m).P.p * (R (n + n₀)).vol ≤ (X.pst + X.Cst) * Cf * (c m).D ^ 2 := by
    calc _ = -((c m).P.p * ((R (n + n₀)).vol - (Q (s2 (n + n₀))).vol)) := by ring
      _ ≤ |(c m).P.p * ((R (n + n₀)).vol - (Q (s2 (n + n₀))).vol)| := neg_le_abs _
      _ = |(c m).P.p| * |(R (n + n₀)).vol - (Q (s2 (n + n₀))).vol| := abs_mul _ _
      _ ≤ (X.pst + X.Cst) * (Cf * (c m).D ^ 2) := mul_le_mul hpb r5 (abs_nonneg _) ((abs_nonneg _).trans hpb)
      _ = _ := by ring
  have hT' : e * (c m).D ^ (3 - 2 * (c m).P.θ₁) ≤ e * (c m).T := mul_le_mul_of_nonneg_left hTge he.le
  have h7 : 0 ≤ e * (c m).D ^ (3 - 2 * (c m).P.θ₁) := by positivity
  have herr' : Cb * br12 (c m).P (c m).Hact (c m).D + (Cf + (X.pst + X.Cst) * Cf) * (c m).D ^ 2 + e / 7 * (c m).D ^ (3 - 2 * (c m).P.γ) ≤
    6 * (e / 7) * (c m).D ^ (3 - 2 * (c m).P.θ₁) := herr
  linarith
/-- **Lemma F.1, first claim**: one constant for all `X` with the same `σ`, whatever `d, K, C₀, C_adm` -/
theorem F_1a_cite {σ₀ cq Cq : ℝ} (hcq : 0 < cq) (h13 : Need_E_13 σ₀) (h15 : Need_E_15_1) :
    ∃ C > 0, ∀ kmax kf : ℝ, (b₀ / 2 : ℝ) ≤ kmax → kf ≤ kmax → ∀ X : Fixd, FixOk X → X.P₀.σ = σ₀ → Need_B_12 X → Core_F1_frame kf rk X → F_1a rk X kmax cq Cq C := by
  obtain ⟨C, hC, h⟩ := F_1a_regular (rk := rk) (Cq := Cq) hcq h13 h15
  refine ⟨C, hC, fun kmax kf hk hkf X hX hσ h12 hfr => ?_⟩
  obtain ⟨Df0, hband⟩ := F_1_band hX hkf h15 h12 hfr
  refine ⟨Df0, fun c hcv _ hD => ev_of_sub fun s hs hf => ?_⟩
  have hc := hcv.old
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (hband _ (sqvSub hcv (hs.comp ht)) (hD.sub (hs.comp ht)) h' C hC).exists
    exact hf _ hn
  · obtain ⟨n, hn⟩ := (h kmax hk X hX hσ _ (hc.sub (hs.comp ht)) (hD.sub (hs.comp ht)) h').exists
    exact hf _ hn
/-- Second claim: `λ_D → 0`. Only D.20 is used on regular sides. -/
theorem F_1b_cite (hX : FixOk X) {cq Cq kmax kf : ℝ} (hkf : kf ≤ kmax) (h15 : Need_E_15_1) (h12 : Need_B_12 X) (hfr : Core_F1_frame kf rk X) : F_1b rk X kmax cq Cq := by
  obtain ⟨Df0, hband⟩ := F_1_band hX hkf h15 h12 hfr
  refine ⟨Df0, fun c hcv _ hD hl e he => ?_⟩
  have hc := hcv.old
  have hcA := hc
  refine ev_of_sub fun s hs hf => ?_
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (hband _ (sqvSub hcv (hs.comp ht)) (hD.sub (hs.comp ht)) h' e he).exists
    exact hf _ hn
  · simp only [LowerCase, not_forall] at hf
    choose Q W ext hQ hQs hadm hfit hbad using hf
    obtain ⟨s2, hs2, q, hq, hD'⟩ := hD.self hcA (hs.comp ht)
    have hl2 := hl.comp (hs.comp (ht.comp hs2)).tendsto_atTop
    have hfin : ∀ᶠ n in atTop, (c (s (t (s2 n)))).H ≠ ⊤ := by
      have hT := (hc.top.comp (hs.comp (ht.comp hs2)).tendsto_atTop).eventually_gt_atTop 1
      filter_upwards [hl2.eventually_lt_const ENNReal.zero_lt_top, hT] with n hn h1 htop
      have hδ : 0 < (c (s (t (s2 n)))).P.δ := by rw [same_δ (hc.pri _).same]; unfold Params.δ; linarith [hX.g11.1]
      have : (c (s (t (s2 n)))).Hact = ⊤ := hact_top (hc.rate _) h1 hδ htop
      have e : (c (s (t (s2 n)))).lam = ⊤ := by unfold Case.lam; rw [this]; exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
      have hn' : (c (s (t (s2 n)))).lam < ⊤ := hn
      rw [e] at hn'; exact (lt_irrefl (⊤ : ℝ≥0∞)) hn'
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hfin
    have hs4 : StrictMono fun n : ℕ => n + n₀ := fun a b h => Nat.add_lt_add_right h n₀
    obtain ⟨-, -, d20⟩ := hD' _ hs4
    obtain ⟨n, hn⟩ := (d20 (hl2.comp hs4.tendsto_atTop) (fun n => Q (t (s2 (n + n₀)))) (fun n => W (t (s2 (n + n₀)))) (fun n => ext (t (s2 (n + n₀))))
      (fun n => ⟨hn₀ _ (Nat.le_add_left _ _), h' _, hQ _, hQs _, hadm _, hfit _⟩) e he).exists
    exact hbad _ hn


/-- F.1 for all prices from F.1 along sequences of prices, `C ≤ C_adm` -/
theorem F_1t_of {rk : RankRule} {X : Fixd} {kmax cq Cq C : ℝ} (h : F_1a rk X kmax cq Cq C) (hC : C ≤ X.Cadm) :
    ∃ Df0 : ℝ, ∀ c : ℕ → Case, Sqv rk X Df0 c → AtDs kmax cq Cq c → ∀ᶠ n in atTop, LowerAt (c n).P (c n).Φ X.Cadm (c n).D := by
  obtain ⟨Df0, h⟩ := h
  refine ⟨Df0, fun c hc hA => ev_of_sub fun s hs hf => ?_⟩
  simp only [FH.U.LowerAt, not_forall] at hf
  choose Q H Ha lam ext a1 a2 a3 a4 a5 a6 a7 using hf
  have hcs := hc.old.sub hs
  by_cases hz : ∀ᶠ n in atTop, H n ≠ 0
  swap
  · -- `H = 0` is below the price range for large `D`
    rw [not_eventually] at hz
    obtain ⟨n, h1, h2⟩ := (hz.and_eventually (hcs.top.eventually_gt_atTop 0)).exists
    have := a3 n
    rw [not_not.1 h1, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (mul_pos (cstar_pos _) (Real.rpow_pos_of_pos h2 _)))
  obtain ⟨n0, hz⟩ := eventually_atTop.1 hz
  have hsh : StrictMono fun n : ℕ => n + n0 := fun a b h => Nat.add_lt_add_right h n0
  set c' : ℕ → Case := fun n => { c (s (n + n0)) with H := H (n + n0), Hact := Ha (n + n0) } with hc'
  have hS := hc.old.sub (hs.comp hsh)
  have hq : FH.U.Sq rk X c' := ⟨hS.top, fun n => ⟨(hS.pri n).same, (hS.pri n).std, (hS.pri n).par, (hS.pri n).c11, (hS.pri n).F, (hS.pri n).P, (hS.pri n).L, (hS.pri n).d4⟩,
    fun n => a4 _, fun n => hz _ (Nat.le_add_left _ _)⟩
  have hD : FH.U.AtDs kmax cq Cq c' := fun φ hφ => by
    obtain ⟨s2, a, q, b, d⟩ := hA (fun n => s (φ n + n0)) (hs.comp (hsh.comp hφ))
    exact ⟨s2, a, q, b, fun s' hs' c2 h2 => d s' hs' c2 fun n => by obtain ⟨x, y, z, w⟩ := h2 n; exact ⟨x, y, z, w⟩⟩
  obtain ⟨n, hn, h1⟩ := ((h c' ⟨hq, fun n => ⟨hq.pri n, (hc.pri (s (n + n0))).F, (hc.pri (s (n + n0))).df⟩⟩ (fun n => a3 _) hD).and (hq.top.eventually_ge_atTop 0)).exists
  refine a7 (n + n0) (le_trans (EReal.coe_le_coe_iff.2 ?_) (hn _ _ _ (a1 (n + n0)) (a2 _) (a5 _) (a6 _)))
  have : 0 ≤ (c' n).T := by unfold Case.T TT; have : (0:ℝ) ≤ (c' n).D := h1; positivity
  have := mul_le_mul_of_nonneg_right hC this
  change (c' n).P.p * _ - X.Cadm * (c' n).T ≤ (c' n).P.p * _ - C * (c' n).T
  linarith

set_option maxHeartbeats 2000000 in
theorem F22_II (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (hcn : Need_CapsNear rk X) {kmax cq Cq : ℝ} (h1 : F_1b rk X kmax cq Cq) (h6 : F_6 rk X)
    (h12 : F_12v rk X) (h17 : F_17av rk X) : ∃ Df0, ∀ (c : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag), Sqv rk X Df0 c → LargeH c → AtDs kmax cq Cq c → Tendsto (fun n => (c n).lam) atTop (𝓝 0) →
      (∀ n, Fails rk X (c n) (w n) (e n)) → False := by
  classical
  obtain ⟨D1, hA⟩ := contra_core hX hm h8 hwf h17 1 7
  obtain ⟨D2, hB⟩ := F_17b_cite hX hm h8 h12 1 7 (X.d / 4) (1 / 8) (by have := hX.dd.1; positivity) (by norm_num)
  obtain ⟨C, hC, hB⟩ := hB 1 one_pos 0
  obtain ⟨D6, h6⟩ := h6
  obtain ⟨D7, h1⟩ := h1
  obtain ⟨C6, hC6, h6⟩ := h6 0
  refine ⟨max D7 (max D6 (max D1 D2)), fun c w e hsq hr hAt hl hf => ?_⟩
  set κ := min 1 (1 / (32 * C))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκC : C * κ ≤ 1 / 32 := by
    calc _ ≤ C * (1 / (32 * C)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hq := hsq.old
  have hsq7 : Sqv rk X D7 c := ⟨hq, fun n => ⟨(hsq.pri n).old, (hsq.pri n).F, (le_max_left _ _).trans (hsq.pri n).df⟩⟩
  replace hsq : Sqv rk X (max D6 (max D1 D2)) c := ⟨hq, fun n => ⟨(hsq.pri n).old, (hsq.pri n).F, (le_max_right _ _).trans (hsq.pri n).df⟩⟩
  have hκd : 0 < X.κd := hX.g8.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_rates hX hq C6 hκ).and ((Hm_small hX hq hr hl hκ).and ((h1 c hsq7 hr hAt hl κ hκ).and ((h6 c ⟨hq, fun n => ⟨(hsq.pri n).old, (hsq.pri n).F, (le_max_left _ _).trans (hsq.pri n).df⟩⟩ hr hl).and
    ((hl.eventually_lt_const ENNReal.zero_lt_top).and ((hq.top.eventually_gt_atTop 1).and ((hq.top.eventually_ge_atTop (4000 / X.d)).and
      (hq.top.eventually ((tendsto_rpow_neg_atTop (half_pos hκd)).eventually_lt_const hκ)))))))))
  have hs : StrictMono fun n : ℕ => n + N := fun a b h => Nat.add_lt_add_right h N
  replace hN := fun n : ℕ => hN (n + N) (Nat.le_add_left _ _)
  set c' := fun n => c (n + N)
  set B' : ℕ → ℝ := fun n => (κ + (c' n).D ^ (-(c' n).P.δ) + C6 * (c' n).D ^ (-(c' n).P.δ / 2)) * (c' n).T with hB'
  set w' : ℕ → Wit := fun n => (w (n + N)).withB (B' n) with hw'
  set gg : ℕ → ℝ := fun n => (Hm (c' n).Hact (w' n).m).toReal with hgg
  have hq' : Sq rk X c' := hq.sub hs
  have hD1 : ∀ n, 1 ≤ (c' n).D := fun n => by linarith [(hN n).1.1]
  have hT0 : ∀ n, 0 ≤ (c' n).T := fun n => T_nn (by linarith [hD1 n])
  have hAd : ∀ n, Adm (c' n).P (c' n).H (w' n).Q (w' n).wall := fun n => ⟨(hf (n + N)).adm.2.1, hcn (c (n + N)) (w (n + N)) (e (n + N)) (hf (n + N))⟩
  have hggT : ∀ n, gg n ≤ κ * (c' n).T := fun n => by
    have := (hN n).2.1 _ _ (hf (n + N)).cube.1 (hf (n + N)).cube.2 (hAd n)
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ.le (hT0 n)) this
  have hA6 : ∀ n, (w' n).A (c' n) (gg n) ≤ 6 * κ * (c' n).T := fun n => by
    obtain ⟨r1, r2, r3, r4, -⟩ := (hN n).1
    have := fail_A (g := gg n) hX (hq'.pri n) (hD1 n) (hf (n + N)) hκ.le hC6.le r2 hκ1 r3 r4
    have h2 := hggT n
    change (w' n).A (c' n) (gg n) ≤ _ at this
    linarith
  have hHtop : ∀ n, (c' n).H ≠ ⊤ := fun n htop => by
    have hδ : 0 < (c' n).P.δ := by rw [same_δ (hq'.pri n).same]; unfold Params.δ; linarith [hX.g11.1]
    have h3 : (c' n).Hact = ⊤ := hact_top (hq'.rate n) (hN n).2.2.2.2.2.1 hδ htop
    have h4 : (c' n).lam = ⊤ := by unfold Case.lam; rw [h3]; exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    have h5 : (c' n).lam < ⊤ := (hN n).2.2.2.2.1
    rw [h4] at h5; exact (lt_irrefl (⊤ : ℝ≥0∞)) h5
  have hev : ∀ n fl, (w' n).ev fl = (e (n + N)).prob rk (c' n).P (c' n).H ((w' n).h fl) := fun n fl => (hf (n + N)).ev fl
  have hW : ∀ {D' : ℝ}, D' ≤ max D6 (max D1 D2) → WSqv rk X D' 1 7 1 0 .zero c' w' gg := fun hD' => by
    refine ⟨⟨hq', fun n => ⟨(hsq.pri _).old, (hsq.pri _).F, hD'.trans (hsq.pri _).df⟩⟩, fun n => hr _, fun n => ?_, fun n => (hf (n + N)).graph.2, fun n k ev => ?_,
      hl.comp hs.tendsto_atTop, ⟨rfl, fun n => ⟨(hf (n + N)).adm.1, hHtop n, rfl⟩⟩, fun n => (hA6 n).trans ?_⟩
    · exact fail_ok hX (hq'.pri n) (hD1 n) (hf (n + N)) (hcn _ _ _ (hf (n + N))) (hN n).2.2.1 (hN n).2.2.2.1
    · simp only [hev]; exact prob_meas hm _ _ _ _ _ _ k ev
    · have := hT0 n; nlinarith
  refine hA 1 one_pos 0 .zero c' w' gg (hW ((le_max_left _ _).trans (le_max_right _ _))) (fun n => e (n + N)) (fun n => (hf (n + N)).extra) hev ?_
  filter_upwards [hB .zero c' w' gg (hW ((le_max_right _ _).trans (le_max_right _ _)))] with n hn
  obtain ⟨hr1, -, -⟩ := extra_cnd hX (hq'.pri n).same.2.2.2.2.2.2.2.2.2 (hN n).2.2.2.2.2.2.1 (hf (n + N)).extra
  have h2 := hn _ hr1 1 one_pos le_rfl
  have hTp : 0 < (c' n).T := by
    have := amp_pos (c' n).P (c' n).H (by linarith [hD1 n] : 0 < (c' n).D)
    have := hD1 n
    unfold Case.T TT; positivity
  refine le_trans (EC_mono _ _ _ fun fl Q' => ?_) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  · show bad5 rk (c' n) _ _ ≤ trR rk (c' n) 1 _ _
    unfold bad5; split
    · assumption
    · exact zero_le _
  · rw [Real.one_rpow, one_mul]
    have b1 : Ahat X (c' n) (w' n) (gg n) / (c' n).T = (w' n).A (c' n) (gg n) / (c' n).T + (c' n).D ^ (-(X.κd) / 2) := by unfold Ahat; field_simp
    have b2 : (w' n).A (c' n) (gg n) / (c' n).T ≤ 6 * κ := by rw [div_le_iff₀ hTp]; exact hA6 n
    have b3 : (c' n).D ^ (2 + 2 * (c' n).P.σ) / (c' n).T ≤ κ := by rw [div_le_iff₀ hTp]; exact (hN n).1.2.2.2.2
    have b4 : (c' n).D ^ (-(X.κd) / 2) ≤ κ := by rw [neg_div]; exact (hN n).2.2.2.2.2.2.2.le
    rw [b1]
    calc _ ≤ C * (8 * κ) := by gcongr; linarith
      _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem F.22** at fixed constants `X`, from its citations; Lemma F.1 at `D` (first claim) is a hypothesis on the sequence (J.3, step 4 comes before step 8) -/
theorem F_22_cite (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (hcn : Need_CapsNear rk X) (h13 : Need_B_13 rk X) {kmax cq Cq : ℝ}
    (h1b : F_1b rk X kmax cq Cq) (h6 : F_6 rk X) (h12 : F_12v rk X) (h17 : F_17av rk X) (hcore : Core_F22 rk X kmax cq Cq) :
    ∃ Df0, ∀ c, Sqv rk X Df0 c → (∀ n, LowerAt (c n).P (c n).Φ X.Cadm (c n).D) → AtDG X kmax cq Cq c → ∀ᶠ n in atTop, AssertFv rk X (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D := by
  classical
  obtain ⟨Dc, hcore⟩ := hcore
  obtain ⟨D1, h13⟩ := h13
  obtain ⟨D2, h2⟩ := F22_II hX hm h8 hwf hcn h1b h6 h12 h17
  obtain ⟨D3, h3⟩ := F22_III hX hm h8 hwf hcn h6 h17
  refine ⟨max (max Dc D1) (max D2 D3), fun c hsq hL hAt => ev_of_sub fun s hs hbad => ?_⟩
  set DD := max (max Dc D1) (max D2 D3)
  choose H Ha w e hH0 hB9 hF using fun n => fails_of_not (hbad n)
  set c1 : ℕ → Case := fun n => { c (s n) with H := H n, Hact := Ha n } with hc1
  have hsq1 : Sqv rk X DD c1 := by
    refine ⟨⟨hsq.old.top.comp hs.tendsto_atTop, fun n => ?_, hB9, hH0⟩, fun n => ⟨?_, (hsq.pri (s n)).F, (hsq.pri (s n)).df⟩⟩ <;>
    exact ⟨(hsq.old.pri _).same, (hsq.old.pri _).std, (hsq.old.pri _).par, (hsq.old.pri _).c11, (hsq.old.pri _).F, (hsq.old.pri _).P, (hsq.old.pri _).L, (hsq.old.pri _).d4⟩
  have sub : ∀ {D' : ℝ} {t : ℕ → ℕ}, StrictMono t → D' ≤ DD → Sqv rk X D' (c1 ∘ t) := fun ht h =>
    ⟨hsq1.old.sub ht, fun n => ⟨(hsq1.pri _).old, (hsq1.pri _).F, h.trans (hsq1.pri _).df⟩⟩
  have ds : ∀ {t : ℕ → ℕ}, StrictMono t → AtDs kmax cq Cq (c1 ∘ t) := fun {t} ht φ hφ => by
    obtain ⟨s2, a, q, b, d⟩ := hAt.toDs (s ∘ t ∘ φ) (hs.comp (ht.comp hφ))
    exact ⟨s2, a, q, b, fun s' hs' c' hc' => d s' hs' c' fun n => by obtain ⟨h1, h2, h3, h4⟩ := hc' n; exact ⟨h1, h2, h3, h4⟩⟩
  have low : ∀ {t : ℕ → ℕ} (hr : ∀ n, Range (c1 (t n))) (n : ℕ), LowerCase (c1 (t n)) X.Cadm := fun {t} hr n Q lam ext a1 a2 a3 a4 =>
    hL (s (t n)) Q (H (t n)) (Ha (t n)) lam ext a1 a2 (hr n) (hB9 (t n)) a3 a4
  -- Range I
  rcases dich fun n => Range (c1 n) with ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩
  swap
  · obtain ⟨n, hn⟩ := (h13 _ (sub ht ((le_max_right _ _).trans (le_max_left _ _))) hr).exists
    exact hn _ _ (hF (t n))
  obtain ⟨ℓ, -, u, hu, hl⟩ := isCompact_univ.tendsto_subseq (x := fun n => (c1 (t n)).lam) fun n => Set.mem_univ _
  have htu := ht.comp hu
  by_cases hℓ : ℓ = 0
  · -- Range II
    subst hℓ
    exact h2 (c1 ∘ (t ∘ u)) (w ∘ (t ∘ u)) (e ∘ (t ∘ u)) (sub htu ((le_max_left _ _).trans (le_max_right _ _))) (fun n => hr _) (ds htu) hl fun n => hF _
  -- Ranges III, IV
  have main : ∀ v : ℕ → ℕ, StrictMono v → ((∀ n, (c1 (t (u (v n)))).H = ⊤) ∨ ∀ n, (c1 (t (u (v n)))).H ≠ ⊤) → False := by
    intro v hv hHv
    have h4 := hs.comp (htu.comp hv)
    obtain ⟨s', hs', q, hqo, hq, hthm⟩ := hAt _ h4
    have h5 := htu.comp (hv.comp hs')
    set j := (t ∘ u) ∘ (v ∘ s')
    have hS := sub h5 (le_refl DD)
    obtain ⟨d17, d19, d20⟩ := hthm id strictMono_id (c1 ∘ j) (fun n => ⟨_, _, rfl, hH0 _, hB9 _⟩)
    have hl' : Tendsto (fun n => ((c1 ∘ j) n).lam) atTop (𝓝 ℓ) := hl.comp (hv.comp hs').tendsto_atTop
    have hH' : (∀ n, ((c1 ∘ j) n).H = ⊤) ∨ ∀ n, ((c1 ∘ j) n).H ≠ ⊤ := hHv.imp (fun h n => h (s' n)) fun h n => h (s' n)
    refine h3 (c1 ∘ j) (w ∘ j) (e ∘ j) ℓ hℓ (sub h5 ((le_max_right _ _).trans (le_max_right _ _))) (fun n => hr _) hl' hH' (low fun n => hr _) (fun n => hF _) ?_
    exact hcore (c1 ∘ j) (w ∘ j) (e ∘ j) q ℓ hℓ (sub h5 ((le_max_left _ _).trans (le_max_left _ _))) (fun n => hr _) hl' hH' hqo hq d17 d19 d20 fun n => hF _
  rcases dich fun n => (c1 (t (u n))).H = ⊤ with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
  · exact main v hv (.inl h)
  · exact main v hv (.inr h)


#print axioms F_1a_cite
#print axioms F_1b_cite
#print axioms F_1t_of
#print axioms F_22_cite
end FH.U.Y
