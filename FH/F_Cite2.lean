/-
FH.F_Cite2: Lemma F.1 completed (the band `c_*D^{ξ₁} ≤ H ≤ D^{ξ₁}`, and the `o(T)` claims), l. 3582–3583, with citations applied.
-/
import FH.F_Cite1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-! ## Powers -/
theorem small_pow {u v : ℝ} (h : u < v) (C : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ x : ℝ in atTop, C * x ^ u ≤ e * x ^ v := by
  have h1 := (tendsto_rpow_neg_atTop (sub_pos.2 h)).const_mul |C|
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const he, eventually_gt_atTop 0] with x hx h0
  have e1 : x ^ u = x ^ (-(v - u)) * x ^ v := by rw [← Real.rpow_add h0]; congr 1; ring
  have hv := Real.rpow_pos_of_pos h0 v
  have hu := Real.rpow_pos_of_pos h0 u
  calc C * x ^ u ≤ |C| * x ^ u := by gcongr; exact le_abs_self C
    _ = |C| * x ^ (-(v - u)) * x ^ v := by rw [e1]; ring
    _ ≤ e * x ^ v := by gcongr

theorem same_ξ {P₀ P : Params} (h : SameP P₀ P) : P.ξ₁ = P₀.ξ₁ := by unfold Params.ξ₁; rw [h.2.2.2.2.1, h.2.2.2.2.2.1]
theorem same_δ {P₀ P : Params} (h : SameP P₀ P) : P.δ = P₀.δ := by unfold Params.δ; rw [h.2.2.1]
theorem same_cstar {P₀ P : Params} (h : SameP P₀ P) : cstar P = cstar P₀ := by
  unfold cstar; rw [same_ξ h, h.2.2.2.2.2.2.2.2.2]
theorem cstar_pos (P : Params) : 0 < cstar P := by unfold cstar; positivity
theorem ξ_pos (hX : FixOk X) : 0 < X.P₀.ξ₁ := by linarith [hX.g11.1, hX.g11.2.2.2.2.2.1]
theorem θ_pos (hX : FixOk X) : 0 < X.P₀.θ₁ := by linarith [hX.g11.1, hX.g11.2.2.2.2.1]

/-- a screened side has `a ≥ s^{-θ₁}` (equality in fact), so `T ≥ s^{3-2θ₁}` -/
theorem T_screened {P : Params} (hp : 0 < P.p₁) {H : ℝ≥0∞} (hH : H ≠ 0) {s : ℝ} (hs : 0 < s) (h : Screened P H s) : s ^ (3 - 2 * P.θ₁) ≤ TT P H s := by
  have h1 : s ^ (-P.θ₁) ≤ (H ^ (-P.p₁)).toReal := by
    have hfin : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    rw [← ENNReal.toReal_rpow]
    have hpos : 0 < H.toReal := ENNReal.toReal_pos hH hfin
    have hle : H.toReal ≤ s ^ P.ξ₁ := ENNReal.toReal_le_of_le_ofReal (by positivity) h
    calc s ^ (-P.θ₁) = (s ^ P.ξ₁) ^ (-P.p₁) := by
          rw [← Real.rpow_mul hs.le]; congr 1; unfold Params.ξ₁; field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have h2 : s ^ (-P.θ₁) ≤ amp P H s := (le_min le_rfl h1).trans (le_max_right _ _)
  have h3 := Real.rpow_pos_of_pos hs (-P.θ₁)
  calc s ^ (3 - 2 * P.θ₁) = (s ^ (-P.θ₁)) ^ 2 * s ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; push_cast; ring
    _ ≤ _ := by unfold TT; gcongr
theorem TT_mono_top (P : Params) (hp : 0 < P.p₁) (H : ℝ≥0∞) {s : ℝ} (hs : 0 < s) : TT P ⊤ s ≤ TT P H s ∧ TT P ⊤ s = s ^ (3 - 2 * P.γ) := by
  have e : amp P ⊤ s = s ^ (-P.γ) := by
    have h : ((⊤ : ENNReal) ^ (-P.p₁)).toReal = 0 := by rw [ENNReal.top_rpow_of_neg (by linarith)]; rfl
    simp [amp, h, min_eq_right (Real.rpow_nonneg hs.le (-P.θ₁)), max_eq_left (Real.rpow_nonneg hs.le (-P.γ))]
  have hg := Real.rpow_pos_of_pos hs (-P.γ)
  constructor
  · unfold TT; rw [e]; gcongr; exact le_max_left _ _
  · unfold TT; rw [e, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; push_cast; ring

/-! ## "Free pins only increase it" -/
theorem weight_mono (P : Params) {g : ℝ} (hg : 0 ≤ g) (b Φ Q w w' pres) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P 0 b Φ Q w w' pres ts ev ≤ weight P g b Φ Q w w' pres ts ev := by
  have hτ := P.hτ
  unfold weight
  simp only
  split
  · apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_) (Real.exp_pos _).le
    · cases ev i <;> simp only [amplitude] <;> positivity
    · cases ev i <;> simp only [amplitude]
      · exact le_rfl
      · have : 0 ≤ Real.sqrt 2 * g * P.τ := by positivity
        simpa using this
  · exact le_rfl
theorem Zo_mono (P : Params) {g : ℝ} (hg : 0 ≤ g) (b Φ ext Q lam) : Zo P 0 b Φ ext Q lam ≤ Zo P g b Φ ext Q lam := by
  unfold Zo ZoF kernelF
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => mul_le_mul' (weight_mono P hg _ _ _ _ _ _ ts ev) le_rfl
theorem gOf_nonneg (H : ℝ≥0∞) : 0 ≤ gOf H := by unfold gOf; split <;> positivity
theorem logZ_mono {z z' : ℝ≥0∞} (h : z ≤ z') : logZ z ≤ logZ z' := by
  unfold logZ
  by_cases h0 : z = 0
  · simp [h0]
  by_cases h1 : z' = ⊤
  · by_cases h2 : z = ⊤ <;> simp [h1, h0]
  have h2 : z ≠ ⊤ := ne_top_of_le_ne_top h1 h
  have h3 : z' ≠ 0 := fun e => h0 (le_zero_iff.1 (e ▸ h))
  simp only [h0, h1, h2, h3, if_false]
  exact_mod_cast Real.log_le_log (ENNReal.toReal_pos h0 h2) (ENNReal.toReal_mono h1 h)

/-! ## Cited: second claim of Lemma B.12 -/
/-- `Q'`: the union of the elementary cells not touching `∂Q` -/
def inner (P : Params) (Q : Box) : Box :=
  let J := lastLevel P.B Q.s
  let X1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J
  let X2 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J
  let l := tplane Q J (2 ^ J - 1) - tplane Q J 1
  { x1 := X1 1, x2 := X2 1, L1 := (X1 (2 ^ J - 1) - X1 1).toNat, L2 := (X2 (2 ^ J - 1) - X2 1).toNat, t0 := tplane Q J 1,
    len := if 0 < l then l else 1, s := Q.s, ph := Q.ph, hlen := by split <;> [assumption; exact one_pos] }
/-- record with end words only -/
def bare (w w' : Word) : Record := ⟨w, w', []⟩
/-- even parity on the elementary time tiles of `Q'` -/
def EvenT (P : Params) (Q : Box) (w : Word) : Prop := ∀ k1 k2, 1 ≤ k1 → k1 + 1 < 2 ^ lastLevel P.B Q.s → 1 ≤ k2 → k2 + 1 < 2 ^ lastLevel P.B Q.s →
  parity (Tile.sites Q ⟨.tlo, lastLevel P.B Q.s, k1, k2⟩) w = 0
/-- the bracket of (B24) with `(ε₀+|b|)s³` replaced by `s²` -/
def br12 (P : Params) (Hact : ℝ≥0∞) (s : ℝ) : ℝ := s ^ (2 + 3 * P.σ) * (Hact.toReal + s ^ (4 * P.σ) + Real.log s) + s ^ (2 + P.σ) + s ^ 2
/-- Lemma B.12 (l. 859), "More generally": tests 1–4 at `(s,H)`, `H ≤ s^{ξ₁}`, `H_act ≤ H`, `b = 0`, any end words of `Q'`, even on each tile -/
def Need_B_12 (X : Fixd) : Prop := ∃ C > 0, ∃ s₀ : ℝ, ∀ (P : Params) (Φ : MPot) (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM) (w w' : Word),
  SameP X.P₀ P → 0 ≤ P.ε₀ → |P.μ| ≤ X.Cst * P.ε₀ → PotOkM P.ε₀ Φ → Q.IsCube → s₀ ≤ Q.s → H ≠ 0 → Screened P H Q.s → Hact ≤ H →
  (WellFormed Q lam ∧ lam.added = [] ∧ CapsNear Q lam) → (test1 H Q lam ∧ test2 P (tol₀ P) Q lam ∧ test3 P Q lam ∧ test4 P (tol₀ P) H Q lam) →
  ext.fits Q lam → EvenT P Q w → EvenT P Q w' → ∀ x : ℝ, lower x (Zo P (gOf Hact) 0 Φ .open_ (inner P Q) (bare w w')) →
    lower (x - C * br12 P Hact Q.s) (Zo P (gOf Hact) 0 Φ ext Q lam)

/-- Core for l. 3582, "Take at both ends one word `w` … So it is admitted at `H = ∞`": there are one word `w`, even on the elementary
tiles, and a near-cube `Q''` (`Q'` with its time faces moved by at most `2η`) on which the record without incidences is in the class
𝒜(1) at `H = ∞` and has normalised fluxes tending to `0`; the move costs at most `C D²`, and so does the volume. It assumes no bound
on a kernel except the comparison of `Q'` and `Q''` ("a history of weight at least `e^{-Cε₀D²}`"). -/
def Core_F1_frame (rk : RankRule) (X : Fixd) : Prop := ∃ C > 0, ∃ k₀ : ℝ, ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → ∀ Q : ℕ → Box,
  (∀ n, (Q n).IsCube ∧ (Q n).s = (c n).D) → ∃ (R : ℕ → Box) (w : ℕ → Word) (n₀ : ℕ), (∀ n ≥ n₀, (R n).IsNearCube k₀ ∧ (R n).s = (c n).D ∧
    ClassA (c n).P 1 1 (R n) (bare (w n) (w n)) ∧ EvenT (c n).P (Q n) (w n) ∧ |(R n).vol - (Q n).vol| ≤ C * (c n).D ^ 2 ∧
    ∀ x : ℝ, lower x (Zo (c n).P 0 0 (c n).Φ .open_ (R n) (bare (w n) (w n))) →
      lower (x - C * (c n).D ^ 2) (Zo (c n).P 0 0 (c n).Φ .open_ (inner (c n).P (Q n)) (bare (w n) (w n)))) ∧
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) R (fun n => bare (w n) (w n)) fun _ => 0

theorem lower_mono {x y : ℝ} {Z : ℝ≥0∞} (h : y ≤ x) (hx : lower x Z) : lower y Z := le_trans (by exact_mod_cast h) hx

theorem zero_pair (f : V3 → ℝ) : FluxSys.pair (fun _ => 0) f 0 := by simp [FluxSys.pair]

theorem Sq.toTop {c : ℕ → Case} (h : Sq rk X c) : Sq rk X fun n => { c n with H := ⊤, Hact := ⊤ } :=
  ⟨h.top, fun n => ⟨(h.pri n).same, (h.pri n).std, (h.pri n).par, (h.pri n).c11, (h.pri n).F, (h.pri n).P, (h.pri n).L, (h.pri n).d4⟩,
    fun _ => ⟨le_top, le_rfl⟩, fun _ => ENNReal.top_ne_zero⟩

/-- all the error terms of the band are `o(D^{3-2θ₁})` -/
theorem band_err (hX : FixOk X) (C p' : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ D : ℝ in atTop, ∀ (P : Params) (Hact : ℝ≥0∞), SameP X.P₀ P → Hact.toReal ≤ D ^ P.ξ₁ →
    C * br12 P Hact D + p' * D ^ 2 + e * D ^ (3 - 2 * P.γ) ≤ 6 * e * D ^ (3 - 2 * P.θ₁) := by
  have g := hX.g11; have g4 := hX.g4; have g12 := hX.g12
  have hξ := ξ_pos hX
  have s1 := small_pow (show 2 + 3 * X.P₀.σ + X.P₀.ξ₁ < 3 - 2 * X.P₀.θ₁ by linarith) |C| he
  have s2 := small_pow (show 2 + 3 * X.P₀.σ + 4 * X.P₀.σ < 3 - 2 * X.P₀.θ₁ by linarith) (|C| + |C| / X.P₀.σ) he
  have s3 := small_pow (show 2 + X.P₀.σ < 3 - 2 * X.P₀.θ₁ by linarith) |C| he
  have s4 := small_pow (show (2 : ℝ) < 3 - 2 * X.P₀.θ₁ by linarith) (|C| + |p'|) he
  filter_upwards [s1, s2, s3, s4, eventually_ge_atTop 1] with D h1 h2 h3 h4 hD P Hact hP hH
  have h0 : 0 < D := by linarith
  rw [hP.2.1, hP.2.2.2.2.1]
  rw [same_ξ hP] at hH
  unfold br12; rw [hP.2.2.1]
  have hlog : Real.log D ≤ D ^ X.P₀.σ / X.P₀.σ := Real.log_le_rpow_div h0.le g.1
  have hlog0 := Real.log_nonneg hD
  have hσ4 : D ^ X.P₀.σ ≤ D ^ (4 * X.P₀.σ) := Real.rpow_le_rpow_of_exponent_le hD (by linarith [g.1])
  have hg : D ^ (3 - 2 * X.P₀.γ) ≤ D ^ (3 - 2 * X.P₀.θ₁) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  rw [Real.rpow_add h0] at h1 h2
  rw [show (D : ℝ) ^ (2 : ℝ) = D ^ 2 by norm_cast] at h4
  set y := D ^ (2 + 3 * X.P₀.σ)
  have hy : 0 < y := Real.rpow_pos_of_pos h0 _
  have hH0 := ENNReal.toReal_nonneg (a := Hact)
  have k1 : C * (y * (Hact.toReal + D ^ (4 * X.P₀.σ) + Real.log D)) ≤ |C| * (y * D ^ X.P₀.ξ₁) + (|C| + |C| / X.P₀.σ) * (y * D ^ (4 * X.P₀.σ)) := by
    have hlog' : Real.log D ≤ D ^ (4 * X.P₀.σ) / X.P₀.σ := hlog.trans (by gcongr; exact g.1.le)
    have h40 := Real.rpow_nonneg h0.le (4 * X.P₀.σ)
    calc _ ≤ |C| * (y * (Hact.toReal + D ^ (4 * X.P₀.σ) + Real.log D)) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (y * (D ^ X.P₀.ξ₁ + D ^ (4 * X.P₀.σ) + D ^ (4 * X.P₀.σ) / X.P₀.σ)) := by gcongr
      _ = _ := by ring
  have k2 : C * D ^ (2 + X.P₀.σ) ≤ |C| * D ^ (2 + X.P₀.σ) := by gcongr; exact le_abs_self C
  have k3 : C * D ^ 2 + p' * D ^ 2 ≤ (|C| + |p'|) * D ^ 2 := by nlinarith [le_abs_self C, le_abs_self p', sq_nonneg D]
  have := mul_le_mul_of_nonneg_left hg he.le
  have h5 := mul_pos he (Real.rpow_pos_of_pos h0 (3 - 2 * X.P₀.θ₁))
  linarith

/-- The band: loss `o(T)` (l. 3582). -/
theorem F_1_band (hX : FixOk X) {cq Cq : ℝ} (h15 : Need_E_15_1) (hD : Need_D rk X cq Cq) (h12 : Need_B_12 X) (hfr : Core_F1_frame rk X) :
    ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → (∀ n, Screened (c n).P (c n).H (c n).D) → ∀ e > 0, ∀ᶠ n in atTop, LowerCase (c n) e := by
  obtain ⟨K₁, hK₁, h15⟩ := h15
  obtain ⟨Cb, hCb, sb, h12⟩ := h12
  obtain ⟨Cf, hCf, k₀, hfr⟩ := hfr
  intro A hA c hc hscr e he
  refine ev_of_sub fun s0 hs0 hfail => ?_
  simp only [LowerCase, not_forall] at hfail
  choose Q W ext hQ hQs hadm hfit hbad using hfail
  obtain ⟨s2, hs2, q, hq, hD'⟩ := hD A hA _ (hc.sub hs0).toTop
  have hsq := hc.sub (hs0.comp hs2)
  obtain ⟨R, w, n₀, hR, hfl⟩ := hfr A hA _ hsq (fun n => Q (s2 n)) fun n => ⟨hQ _, hQs _⟩
  have hs4 : StrictMono fun n : ℕ => n + n₀ := fun a b h => Nat.add_lt_add_right h n₀
  obtain ⟨d17, -, -⟩ := hD' _ hs4
  have hz : Cost q ⊤ (fun _ => 0) < er (e / 7) :=
    (h15 q cq Cq hq (fun _ => 0) 0 le_rfl (fun _ _ _ _ _ _ => by simp) (fun f _ => ⟨0, zero_pair f, by simp⟩) ⊤).trans_lt (by simp; positivity)
  have r := d17 1 1 k₀ (fun n => R (n + n₀)) (fun n => bare (w (n + n₀)) (w (n + n₀))) (fun _ => .open_) (fun _ => 0)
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

/-- Lemma F.1, first claim, from the cited statements. -/
theorem F_1a_cite (hX : FixOk X) {cq Cq : ℝ} (hcq : 0 < cq) (h13 : Need_E_13 X.P₀.σ) (h15 : Need_E_15_1) (hD : Need_D rk X cq Cq)
    (h12 : Need_B_12 X) (hfr : Core_F1_frame rk X) : F_1a rk X := by
  obtain ⟨C, hC, h⟩ := F_1a_regular hX hcq h13 h15 hD
  refine ⟨C, hC, fun A hA c hc _ => ev_of_sub fun s hs hf => ?_⟩
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (F_1_band hX h15 hD h12 hfr A hA _ (hc.sub (hs.comp ht)) h' C hC).exists
    exact hf _ hn
  · obtain ⟨n, hn⟩ := (h A hA _ (hc.sub (hs.comp ht)) h').exists
    exact hf _ hn

/-- Second claim: `λ_D → 0`. Only D.20 is used on regular sides. -/
theorem F_1b_cite (hX : FixOk X) {cq Cq : ℝ} (h15 : Need_E_15_1) (hD : Need_D rk X cq Cq) (h12 : Need_B_12 X) (hfr : Core_F1_frame rk X) : F_1b rk X := by
  intro c hc _ hl e he
  have hcA : Sq rk { X with Cadm := X.Cadm } c := hc
  have hA := hX.pos.2.2.2.2.2.1
  refine ev_of_sub fun s hs hf => ?_
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (F_1_band hX h15 hD h12 hfr _ hA _ (hcA.sub (hs.comp ht)) h' e he).exists
    exact hf _ hn
  · simp only [LowerCase, not_forall] at hf
    choose Q W ext hQ hQs hadm hfit hbad using hf
    obtain ⟨s2, hs2, q, hq, hD'⟩ := hD _ hA _ (hcA.sub (hs.comp ht))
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

/-- Third claim: in the band `H_act|m| = o(T)`, from Lemma F.2 (proved). -/
theorem F_1c_proved (hX : FixOk X) : F_1c rk X := by
  obtain ⟨C, hC, h2⟩ := F_2_proved hX
  intro c hc _ hscr e he
  have g := hX.g11; have g4 := hX.g4
  have hB : (0 : ℝ) ≤ X.P₀.B := Nat.cast_nonneg _
  filter_upwards [hc.top.eventually (small_pow (show 2 + 3 * X.P₀.σ + X.P₀.ξ₁ < 3 - 2 * X.P₀.θ₁ by linarith) C he),
    hc.top.eventually_ge_atTop (max 1 X.P₀.B)] with n hn hD Q lam hQ hQs had
  have hP := (hc.pri n).same
  have hD1 := (le_max_left _ _).trans hD
  have hD0 : 0 < (c n).D := by linarith
  have hm := (h2 (c n).P (c n).H Q lam hP (by rw [hQs]; exact hD1)
      (by rw [hQs, hP.2.2.2.2.2.2.2.2.1]; exact (le_max_right _ _).trans hD) hQ (hc.pos n) had.1).1
  have hHa : (c n).Hact ≤ er ((c n).D ^ X.P₀.ξ₁) := (hc.rate n).2.trans (by have := hscr n; unfold Screened at this; rwa [same_ξ hP] at this)
  have hT := T_screened (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (hc.pos n) hD0 (hscr n)
  have habs : ((netCount Q lam).natAbs : ℝ≥0∞) = er |(netCount Q lam : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact (ENNReal.ofReal_natCast _).symm
  unfold Hm
  rw [habs]
  refine (mul_le_mul' hHa le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hQs, hP.2.2.1] at hm
  have hx : (0 : ℝ) < (c n).D ^ X.P₀.ξ₁ := Real.rpow_pos_of_pos hD0 _
  rw [hP.2.2.2.2.1] at hT
  calc (c n).D ^ X.P₀.ξ₁ * |(netCount Q lam : ℝ)| ≤ (c n).D ^ X.P₀.ξ₁ * (C * (c n).D ^ (2 + 3 * X.P₀.σ)) := by gcongr
    _ = C * (c n).D ^ (2 + 3 * X.P₀.σ + X.P₀.ξ₁) := by rw [Real.rpow_add hD0 (2 + 3 * X.P₀.σ)]; ring
    _ ≤ _ := hn
    _ ≤ _ := mul_le_mul_of_nonneg_left hT he.le

theorem F_1_cite (hX : FixOk X) {cq Cq : ℝ} (hcq : 0 < cq) (h13 : Need_E_13 X.P₀.σ) (h15 : Need_E_15_1) (hD : Need_D rk X cq Cq)
    (h12 : Need_B_12 X) (hfr : Core_F1_frame rk X) : F_1 rk X :=
  ⟨F_1a_cite hX hcq h13 h15 hD h12 hfr, F_1b_cite hX h15 hD h12 hfr, F_1c_proved hX⟩

#print axioms F_1_cite
#print axioms F_1c_proved
end FH
