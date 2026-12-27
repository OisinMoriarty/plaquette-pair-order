/-
FH.X_F1: Lemma F.1 and Theorem F.22 with all hypotheses of the cited statements: Lemma B.12 for `ε₀ ≤ 1`; Theorem B.13 for `ν` in its window; Lemma F.6 and the core of
Theorem F.22 given Lemma F.1 at `D`. The proofs are those of FH.Y_F1, FH.U_F22, FH.W_B13. No axioms, no `sorry`.
-/
import FH.Y_F1
import FH.W_B13
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U.X
open FH FH.U.Y FH.U.W
variable {rk : RankRule} {X : Fixd}
/-- NEW: `ε₀ ≤ 1` (standing in Parts B, D: `ε₀ ≤ e^{-4Λ²}`). Lemma B.12 (l. 859), "More generally": tests 1–4 at `(s,H)`, `H ≤ s^{ξ₁}`, `H_act ≤ H`, `b = 0`, any end words of `Q'`, even on each tile -/
def Need_B_12 (X : Fixd) : Prop := ∃ C > 0, ∃ s₀ : ℝ, ∀ (P : Params) (Φ : MPot) (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM) (w w' : Word),
  SameP X.P₀ P → 0 ≤ P.ε₀ → P.ε₀ ≤ 1 → |P.μ| ≤ X.Cst * P.ε₀ → PotOkM P.ε₀ Φ → Q.IsCube → s₀ ≤ Q.s → H ≠ 0 → Screened P H Q.s → Hact ≤ H →
  (WellFormed Q lam ∧ lam.added = [] ∧ CapsNear Q lam) → (test1 H Q lam ∧ test2 P (tol₀ P) Q lam ∧ test3 P Q lam ∧ test4 P (tol₀ P) H Q lam) →
  ExtOk ext Q lam → EvenT P Q w → EvenT P Q w' → ∀ x : ℝ, lower x (Zo P (gOf Hact) 0 Φ .open_ (inner P Q) (bare w w')) →
    lower (x - C * br12 P Hact Q.s) (Zo P (gOf Hact) 0 Φ ext Q lam)
/-- NEW: Lemma F.1 at `D` (F.6 uses it: l. 3889, l. 3929; it is proved before F.6 in the order of J.3). Lemma F.6 (l. 3641), S-prior with a threshold for `D_f` (0.8). -/
def F_6 (rk : RankRule) (X : Fixd) : Prop := ∃ Df0, ∀ ℓ, ∃ C > 0, ∀ c, Sqv rk X Df0 c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) → (∀ n, LowerCase (c n) X.Cadm) →
  ∀ᶠ n in atTop, ∀ Q lam ext b, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → ExtOk ext Q lam →
    B10 (c n).P (c n).D (c n).H b →
    logZ (Zo (c n).P (c n).g 0 (c n).Φ ext Q lam) - ((C * (c n).D ^ (-(c n).P.δ / 2) * (c n).T : ℝ) : EReal) ≤
      logZ (Zo (c n).P (c n).g b (c n).Φ ext Q lam)
/-- Core of Theorem F.22, ranges III, IV; NEW: Lemma F.1 at `D` -/
def Core_F22 (rk : RankRule) (X : Fixd) (kmax cq Cq : ℝ) : Prop := ∃ Df0, ∀ (c : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag) (q : (Fin 3 → ℝ) → ℝ) (ℓ : ℝ≥0∞), ℓ ≠ 0 →
  Sqv rk X Df0 c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) → ((∀ n, (c n).H = ⊤) ∨ ∀ n, (c n).H ≠ ⊤) →
  (∀ n, LowerCase (c n) X.Cadm) → QOk q cq Cq → GAt X c q → (∀ s' : ℕ → ℕ, StrictMono s' → Need_D_17 kmax (c ∘ s') q ∧ Need_D_19 (c ∘ s') q ∧ Need_D_20 (c ∘ s')) →
  (∀ n, Fails rk X (c n) (w n) (e n)) → ∀ᶠ n in atTop, (w n).EC rk (c n) (e n).cnd (bad5 rk (c n)) ≤ er (1 / 4)
/-- RESULT: Theorem B.13 (l. 879); NEW: `ν` in its window (J1), admitted walls with the caps of `G`. Non-vacuity: `Admitted` fixes distinct clock times (test 3), `added = []` and the feet; `GraphOk.dist` separates the nodes -/
def B13F (rk : RankRule) (X : Fixd) : Prop := ∃ Λ₀ D₀ : ℝ, ∀ P : Params, SameP X.P₀ P → 0 ≤ P.ε₀ → P.ε₀ ≤ 1 → |P.μ| ≤ X.Cst * P.ε₀ → |P.ν - 1| ^ 2 ≤ X.Cst * P.ε₀ →
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (Φ : MPot) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (Λ r₀ : ℝ) (e : Flag),
    PotOkM P.ε₀ Φ → Q.IsCube → D₀ ≤ Q.s → H ≠ 0 → Q.s / (2 * P.K ^ 2) ≤ e.r → H ≤ er (e.r ^ P.ξ₁) → B9 P Q.s H Hact → n3 b ≤ 1 →
    Admitted P H Q lam → lam.caps.Perm (capsOf rk Q G) → ExtOk ext Q lam → GraphOk Q G → CapBase G → Λ₀ ≤ Λ → 1 ≤ r₀ → (∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ Q.s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (1.3 * e.r + 17) →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(Q.s ^ (-P.δ) * TT P H Q.s))) * Zo P (gOf Hact) b Φ ext Q lam

theorem need_B13 {rk : RankRule} {X : Fixd} (hX : FixOk X) (h : B13F rk X) : Need_B_13 rk X := by
  obtain ⟨Λ₀, D₀, h⟩ := h
  refine ⟨max 1 Λ₀, fun c hc hr => ?_⟩
  have d0 := hX.dd.1
  have K0 : (256 : ℝ) ≤ X.P₀.K := by exact_mod_cast hX.kk.2.1
  filter_upwards [hc.old.top.eventually_ge_atTop (max (max D₀ 1) (17 * 2 / X.d))] with n hD w e hf
  simp only [max_le_iff] at hD
  obtain ⟨⟨D1, D2⟩, D3⟩ := hD
  have p := (hc.pri n).old
  have sm := p.same
  have Kk : (c n).P.K = X.P₀.K := sm.2.2.2.2.2.2.2.2.2
  have ε1 : (c n).P.ε₀ ≤ 1 := p.par.2.2.2.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (c n).Λ]))
  have Dp : 0 < (c n).D := by linarith
  have hs := hf.cube.2
  have hx := hf.extra
  have KR : (256 : ℝ) ≤ (c n).P.K := by rw [Kk]; exact K0
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  have r2 : (c n).D / (2 * (c n).P.K ^ 2) ≤ e.r := by rw [div_le_iff₀ (by positivity)]; linarith
  have rp : 0 < e.r := lt_of_lt_of_le (by positivity) r2
  have ξe : (c n).P.ξ₁ = X.P₀.ξ₁ := by unfold Params.ξ₁; simp only [sm.2.1, sm.2.2.1, sm.2.2.2.1, sm.2.2.2.2.1, sm.2.2.2.2.2.1]
  have ξ0 : 0 < (c n).P.ξ₁ := by rw [ξe]; exact FH.ξ_pos hX
  have γ0 : 0 < (c n).P.γ := by rw [sm.2.1]; linarith [hX.g12.2.2, hX.g11.1, hX.g11.2.2.2.2.1]
  have Hr : (c n).H ≤ er (e.r ^ (c n).P.ξ₁) := by
    refine (not_le.1 (hr n)).le.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold cstar
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, ← Real.div_rpow Dp.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) (le_trans ?_ r2) ξ0.le
    exact div_le_div_of_nonneg_left Dp.le (by positivity) (by nlinarith)
  have dp : 1.3 * e.r + 17 ≤ X.d * (c n).D := by
    have k8 : 8 / X.d ≤ (c n).P.K := by rw [Kk]; exact hX.kk.2.2
    rw [div_le_iff₀ d0] at k8
    have a : 8 * e.r ≤ X.d * (c n).D := by
      calc 8 * e.r ≤ ((c n).P.K * X.d) * e.r := mul_le_mul_of_nonneg_right k8 rp.le
        _ = X.d * ((c n).P.K * e.r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left x4 d0.le
    rw [div_le_iff₀ d0] at D3
    linarith
  have bb : n3 w.b ≤ 1 := (hf.fld.trans (min_le_left _ _)).trans (Real.rpow_le_one_of_one_le_of_nonpos D2 (by linarith))
  have Λ1 : max 1 Λ₀ ≤ (c n).Λ := by
    have a := (hc.pri n).df
    have b := p.par.2.1
    have c1 := p.par.1
    have : (c n).Df ≤ (c n).Df ^ 4 := by
      calc (c n).Df = (c n).Df ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ c1 (by norm_num)
    linarith
  have r1 : 1 ≤ (c n).r₀ := (Real.one_le_exp (by positivity)).trans p.par.2.2.1
  have key := h (c n).P sm p.par.2.2.2.1 ε1 p.std.1 p.std.2.1 w.Q (c n).H (c n).Hact w.b (c n).Φ w.wall w.ext w.G w.Fl (c n).Λ (c n).r₀ e p.c11 hf.cube.1 (by rw [hs]; exact D1) (hc.old.pos n)
    (by rw [hs]; exact r2) Hr (by rw [hs]; exact hc.old.rate n) bb hf.adm.2.1 hf.adm.2.2 hf.ext hf.graph.1 hf.graph.2 ((le_max_right _ _).trans Λ1) r1 (by rw [hs]; exact hf.ch) (by rw [hs]; exact hf.flags)
    x1 (deep_mono dp x2)
  rw [hs] at key
  refine absurd hf.big (not_lt.2 (le_trans (le_of_eq ?_) key))
  unfold Wit.mass
  congr 1
  funext fl
  rw [mul_one, hf.ev fl]; rfl
/-- The band: loss `o(T)` (l. 3582). -/
theorem F_1_band (hX : FixOk X) {cq Cq kmax kf : ℝ} (hkf : kf ≤ kmax) (h15 : Need_E_15_1) (h12 : Need_B_12 X) (hfr : Y.Core_F1_frame kf rk X) :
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
  have st3 := h12 (c m).P (c m).Φ (Q (s2 (n + n₀))) (c m).H (c m).Hact (W (s2 (n + n₀))) (ext (s2 (n + n₀))) _ _ hP hpr.par.2.2.2.1 (hpr.par.2.2.2.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (c m).Λ]))) hpr.std.1 hpr.c11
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
    ∃ C > 0, ∀ kmax kf : ℝ, (b₀ / 2 : ℝ) ≤ kmax → kf ≤ kmax → ∀ X : Fixd, FixOk X → X.P₀.σ = σ₀ → Need_B_12 X → Y.Core_F1_frame kf rk X → Y.F_1a rk X kmax cq Cq C := by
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
theorem F_1b_cite (hX : FixOk X) {cq Cq kmax kf : ℝ} (hkf : kf ≤ kmax) (h15 : Need_E_15_1) (h12 : Need_B_12 X) (hfr : Y.Core_F1_frame kf rk X) : Y.F_1b rk X kmax cq Cq := by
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


set_option maxHeartbeats 1000000 in
/-- Ranges III and IV of F.22 after Step 5: the witness exists and the contradiction follows from the core bound for test 5. -/
theorem F22_III (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (hcn : Need_CapsNear rk X) (h6 : F_6 rk X)
    (h17 : F_17av rk X) : ∃ Df0, ∀ (c : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag) (ℓ : ℝ≥0∞), ℓ ≠ 0 → Sqv rk X Df0 c → LargeH c →
      Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) → ((∀ n, (c n).H = ⊤) ∨ ∀ n, (c n).H ≠ ⊤) → (∀ n, LowerCase (c n) X.Cadm) → (∀ n, Fails rk X (c n) (w n) (e n)) →
      (∀ᶠ n in atTop, (w n).EC rk (c n) (e n).cnd (bad5 rk (c n)) ≤ er (1 / 4)) → False := by
  classical
  obtain ⟨C1, hC1, hCd⟩ : ∃ C1 : ℝ, 0 < C1 ∧ X.Cadm = C1 := ⟨_, hX.pos.2.2.2.2.2.1, rfl⟩
  obtain ⟨D6, h6⟩ := h6
  obtain ⟨Df0, hA⟩ := contra_core hX hm h8 hwf h17 1 (C1 + 4 + 12)
  obtain ⟨C2, hC2, hF2⟩ := F_2_proved hX
  refine ⟨max D6 Df0, fun c w e ℓ hℓ hsq hr hl hHH hL hf h5 => ?_⟩
  have hL0 := hL
  rw [hCd] at hL
  obtain ⟨C6, hC6, h6⟩ := h6 ℓ
  have hq := hsq.old
  set cρ := (min ℓ 1).toReal / 8
  have hmin0 : min ℓ 1 ≠ 0 := by rw [ne_eq, min_eq_iff]; simp [hℓ]
  have hmint : min ℓ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hcρ : 0 < cρ := by have := ENNReal.toReal_pos hmin0 hmint; positivity
  have hcρ1 : cρ ≤ 1 := by
    have : (min ℓ 1).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right ℓ 1); simpa using this
    show (min ℓ 1).toReal / 8 ≤ 1; linarith
  have h4c : er (4 * cρ) < ℓ := by
    have e1 : 4 * cρ = (min ℓ 1).toReal / 2 := by show 4 * ((min ℓ 1).toReal / 8) = _; ring
    have h2 : er (4 * cρ) < er (min ℓ 1).toReal := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hmin0 hmint)).2 (by
      rw [e1]; have := ENNReal.toReal_pos hmin0 hmint; linarith)
    rw [er_toReal hmint] at h2
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  have hξ : X.P₀.ξ₁ + X.P₀.θ₁ - 1 < 0 := by have := hX.g4; have := θ_pos hX; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_rates hX hq C6 one_pos).and ((Filter.Eventually.of_forall hL).and ((h6 c ⟨hq, fun n => ⟨(hsq.pri n).old, (hsq.pri n).F, (le_max_left _ _).trans (hsq.pri n).df⟩⟩ hr hl hL0).and
    ((hl.eventually_const_lt h4c).and ((hq.top.eventually_ge_atTop X.P₀.B).and
      (hq.top.eventually (small_pow hξ 1 (show 0 < 4 * cρ by positivity))))))))
  have hs : StrictMono fun n : ℕ => n + N := fun a b h => Nat.add_lt_add_right h N
  replace hN := fun n : ℕ => hN (n + N) (Nat.le_add_left _ _)
  set c' := fun n => c (n + N)
  set B' : ℕ → ℝ := fun n => (C1 + (c' n).D ^ (-(c' n).P.δ) + C6 * (c' n).D ^ (-(c' n).P.δ / 2)) * (c' n).T
  set w' : ℕ → Wit := fun n => (w (n + N)).withB (B' n)
  have hq' : Sq rk X c' := hq.sub hs
  have hD1 : ∀ n, 1 ≤ (c' n).D := fun n => by linarith [(hN n).1.1]
  have hT0 : ∀ n, 0 ≤ (c' n).T := fun n => T_nn (by linarith [hD1 n])
  have hev : ∀ n fl, (w' n).ev fl = (e (n + N)).prob rk (c' n).P (c' n).H ((w' n).h fl) := fun n fl => (hf (n + N)).ev fl
  have mk : ∀ (md : Mode) (gg : ℕ → ℝ), md.Ok cρ ℓ c' w' gg → (∀ n, gg n ≤ 12 * (c' n).T) → WSqv rk X Df0 1 (C1 + 4 + 12) cρ ℓ md c' w' gg := by
    intro md gg hg hgT
    refine ⟨⟨hq', fun n => ⟨(hsq.pri _).old, (hsq.pri _).F, (le_max_right _ _).trans (hsq.pri _).df⟩⟩, fun n => hr _, fun n => ?_, fun n => (hf (n + N)).graph.2, fun n k ev => ?_, hl.comp hs.tendsto_atTop, hg, fun n => ?_⟩
    · exact fail_ok hX (hq'.pri n) (hD1 n) (hf (n + N)) (hcn _ _ _ (hf (n + N))) (hN n).2.1 (hN n).2.2.1
    · simp only [hev]; exact prob_meas hm _ _ _ _ _ _ k ev
    · obtain ⟨r1, r2, r3, r4, -⟩ := (hN n).1
      have := fail_A (g := gg n) hX (hq'.pri n) (hD1 n) (hf (n + N)) hC1.le hC6.le r2 le_rfl r3 r4
      have h2 := hgT n
      change (w' n).A (c' n) (gg n) ≤ _ at this
      linarith
  have fin : ∀ (md : Mode) (gg : ℕ → ℝ), WSqv rk X Df0 1 (C1 + 4 + 12) cρ ℓ md c' w' gg → False := fun md gg hW =>
    hA cρ hcρ ℓ md c' w' gg hW (fun n => e (n + N)) (fun n => (hf (n + N)).extra) hev (hs.tendsto_atTop.eventually h5)
  rcases hHH with hH | hH
  · exact fin .top (fun _ => 0) (mk .top _ (fun n => ⟨(hf (n + N)).adm.1, hH _, rfl⟩) fun n => by have := hT0 n; positivity)
  · refine fin .pos (fun n => 2 * cρ * (c' n).a * (c' n).D * |((w' n).m : ℝ)|) (mk .pos _ ⟨hℓ, fun n => ⟨(hf (n + N)).adm.1, hH _, ?_, rfl⟩⟩ fun n => ?_)
    · have h0 : 0 < (c' n).D := by linarith [hD1 n]
      have ha : 0 < (c' n).a := amp_pos _ _ h0
      have h2 : er (4 * cρ) ≤ (c' n).Hact / er ((c' n).a * (c' n).D) := (hN n).2.2.2.1.le
      rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (mul_pos ha h0)).ne') (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)] at h2
      convert h2 using 2; ring
    · have h0 : 0 < (c' n).D := by linarith [hD1 n]
      have hP := (hq'.pri n).same
      have ha : 0 < amp (c' n).P (c' n).H (c' n).D := amp_pos _ _ h0
      have hp1 : 0 < (c' n).P.p₁ := by rw [hP.2.2.2.2.2.1]; exact hX.g12.1
      -- the parent is regular
      have hreg : ¬ Screened (c' n).P (c' n).H (c' n).D := by
        intro hsc
        have t1 := T_screened hp1 (hq'.pos n) h0 hsc
        have t2 : (c' n).D ^ (-X.P₀.θ₁) ≤ amp (c' n).P (c' n).H (c' n).D := by
          refine le_of_sq_le_sq ?_ ha.le
          have hD3 : 0 < (c' n).D ^ 3 := by positivity
          refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) t1) hD3
          rw [hP.2.2.2.2.1, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; congr 1; push_cast; ring
        have h2 : er (4 * cρ) < (c' n).Hact / er ((c' n).a * (c' n).D) := (hN n).2.2.2.1
        have h3 : (c' n).Hact ≤ er ((c' n).D ^ X.P₀.ξ₁) := (hq'.rate n).2.trans (by have := hsc; unfold Screened at this; rwa [same_ξ hP] at this)
        have h4 : (c' n).Hact / er ((c' n).a * (c' n).D) ≤ er (4 * cρ) := by
          have hpos : 0 < (c' n).a * (c' n).D := mul_pos ha h0
          rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
          refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
          have h5 := (hN n).2.2.2.2.2
          rw [Real.rpow_zero, mul_one, one_mul] at h5
          change (c' n).D ^ (X.P₀.ξ₁ + X.P₀.θ₁ - 1) ≤ 4 * cρ at h5
          calc (c' n).D ^ X.P₀.ξ₁ = (c' n).D ^ (X.P₀.ξ₁ + X.P₀.θ₁ - 1) * ((c' n).D ^ (-X.P₀.θ₁) * (c' n).D) := by
                nth_rewrite 4 [← Real.rpow_one (c' n).D]
                rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
            _ ≤ 4 * cρ * ((c' n).a * (c' n).D) := by
                have : (c' n).D ^ (-X.P₀.θ₁) ≤ (c' n).a := t2
                gcongr
        exact absurd h2 (not_lt.2 h4)
      have hQs : (w' n).Q.s = (c' n).D := (hf (n + N)).cube.2
      have hm := (hF2 (c' n).P (c' n).H (w' n).Q (w' n).wall hP (by rw [hQs]; exact hD1 n)
        (by rw [hQs, hP.2.2.2.2.2.2.2.2.1]; exact (hN n).2.2.2.2.1) (hf (n + N)).cube.1 (hq'.pos n) (hf (n + N)).adm.2.1).2
        (by rw [hQs]; exact hreg)
      rw [hQs] at hm
      change |((w' n).m : ℝ)| ≤ 6 * (c' n).a * (c' n).D ^ 2 at hm
      have ha' : 0 < (c' n).a := ha
      calc _ ≤ 2 * 1 * (c' n).a * (c' n).D * (6 * (c' n).a * (c' n).D ^ 2) := by gcongr
        _ = _ := by unfold Case.T TT Case.a; ring
set_option maxHeartbeats 2000000 in
theorem F22_II (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (hcn : Need_CapsNear rk X) {kmax cq Cq : ℝ} (h1 : Y.F_1b rk X kmax cq Cq) (h6 : F_6 rk X)
    (h12 : F_12v rk X) (h17 : F_17av rk X) : ∃ Df0, ∀ (c : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag), Sqv rk X Df0 c → LargeH c → AtDs kmax cq Cq c → Tendsto (fun n => (c n).lam) atTop (𝓝 0) →
      (∀ n, LowerCase (c n) X.Cadm) → (∀ n, Fails rk X (c n) (w n) (e n)) → False := by
  classical
  obtain ⟨D1, hA⟩ := contra_core hX hm h8 hwf h17 1 7
  obtain ⟨D2, hB⟩ := F_17b_cite hX hm h8 h12 1 7 (X.d / 4) (1 / 8) (by have := hX.dd.1; positivity) (by norm_num)
  obtain ⟨C, hC, hB⟩ := hB 1 one_pos 0
  obtain ⟨D6, h6⟩ := h6
  obtain ⟨D7, h1⟩ := h1
  obtain ⟨C6, hC6, h6⟩ := h6 0
  refine ⟨max D7 (max D6 (max D1 D2)), fun c w e hsq hr hAt hl hL hf => ?_⟩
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
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_rates hX hq C6 hκ).and ((Hm_small hX hq hr hl hκ).and ((h1 c hsq7 hr hAt hl κ hκ).and ((h6 c ⟨hq, fun n => ⟨(hsq.pri n).old, (hsq.pri n).F, (le_max_left _ _).trans (hsq.pri n).df⟩⟩ hr hl hL).and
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
    (h1b : Y.F_1b rk X kmax cq Cq) (h6 : F_6 rk X) (h12 : F_12v rk X) (h17 : F_17av rk X) (hcore : Core_F22 rk X kmax cq Cq) :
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
    exact h2 (c1 ∘ (t ∘ u)) (w ∘ (t ∘ u)) (e ∘ (t ∘ u)) (sub htu ((le_max_left _ _).trans (le_max_right _ _))) (fun n => hr _) (ds htu) hl (low fun n => hr _) fun n => hF _
  -- Ranges III, IV
  have main : ∀ v : ℕ → ℕ, StrictMono v → ((∀ n, (c1 (t (u (v n)))).H = ⊤) ∨ ∀ n, (c1 (t (u (v n)))).H ≠ ⊤) → False := by
    intro v hv hHv
    have h4 := hs.comp (htu.comp hv)
    obtain ⟨s', hs', q, hqo, hq, hthm⟩ := hAt _ h4
    have h5 := htu.comp (hv.comp hs')
    set j := (t ∘ u) ∘ (v ∘ s')
    have hS := sub h5 (le_refl DD)
    have dd : ∀ s' : ℕ → ℕ, StrictMono s' → Need_D_17 kmax ((c1 ∘ j) ∘ s') q ∧ Need_D_19 ((c1 ∘ j) ∘ s') q ∧ Need_D_20 ((c1 ∘ j) ∘ s') := fun s' hs' =>
      hthm s' hs' ((c1 ∘ j) ∘ s') (fun n => ⟨_, _, rfl, hH0 _, hB9 _⟩)
    have hl' : Tendsto (fun n => ((c1 ∘ j) n).lam) atTop (𝓝 ℓ) := hl.comp (hv.comp hs').tendsto_atTop
    have hH' : (∀ n, ((c1 ∘ j) n).H = ⊤) ∨ ∀ n, ((c1 ∘ j) n).H ≠ ⊤ := hHv.imp (fun h n => h (s' n)) fun h n => h (s' n)
    refine h3 (c1 ∘ j) (w ∘ j) (e ∘ j) ℓ hℓ (sub h5 ((le_max_right _ _).trans (le_max_right _ _))) (fun n => hr _) hl' hH' (low fun n => hr _) (fun n => hF _) ?_
    exact hcore (c1 ∘ j) (w ∘ j) (e ∘ j) q ℓ hℓ (sub h5 ((le_max_left _ _).trans (le_max_left _ _))) (fun n => hr _) hl' hH' (low fun n => hr _) hqo hq dd fun n => hF _
  rcases dich fun n => (c1 (t (u n))).H = ⊤ with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
  · exact main v hv (.inl h)
  · exact main v hv (.inr h)



#print axioms need_B13
#print axioms F_1a_cite
#print axioms F_1b_cite
#print axioms F_22_cite
end FH.U.X
