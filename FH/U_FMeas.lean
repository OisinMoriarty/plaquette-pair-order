/-
FH.U_FMeas: F.17 (F28), F.17 last claim, F.18, F.19 for the repaired S-prior: proofs of FH.FR_Meas, FR_Cite, FR_Cite2.
No axioms, no `sorry`.
-/
import FH.U_FStmt
import FH.FR_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U
open FH
variable {rk : RankRule} {X : Fixd}
theorem Sq.sub {c : ℕ → Case} (h : Sq rk X c) {s : ℕ → ℕ} (hs : StrictMono s) : Sq rk X (c ∘ s) :=
  ⟨h.top.comp hs.tendsto_atTop, fun _ => h.pri _, fun _ => h.rate _, fun _ => h.pos _⟩
theorem hyp_a {c : ℕ → Case} (h : Sq rk X c) (hX : FixOk X) : Tendsto (fun n => (c n).a) atTop (𝓝 0) := by
  have hs := hX.g11
  have g0 : 0 < X.P₀.γ := by linarith [hX.g12.2.2, hs.1, hs.2.2.2.2.1]
  have t0 : 0 < X.P₀.θ₁ := by linarith [hs.1, hs.2.2.2.2.1]
  have hm := ((tendsto_rpow_neg_atTop g0).max (tendsto_rpow_neg_atTop t0)).comp h.top
  rw [max_self] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [h.top.eventually_gt_atTop 0] with n hn using (amp_pos _ _ hn).le
  · refine Eventually.of_forall fun n => ?_
    obtain ⟨_, e1, _, _, e2, _⟩ := (h.pri n).same
    have := amp_le (c n).P (c n).H (c n).D
    rw [e1, e2] at this; exact this
open Classical in
/-- NAMED ASSUMPTION (measurability, not discussed in the text): admission, the tests except 5 and the trace sum are measurable in event times, side
and shift (the trace sum also for each level), and the weight of a history is measurable in the event times. It is a condition on the rank rule `rk`: an arbitrary rule could be
non-measurable in the time of the cube. For the rule of B.D3 these are finite combinations of Borel functions. -/
structure MeasOk (rk : RankRule) : Prop where
  adm : ∀ P H, JM fun h Q' => if Admitted P H Q' (candRec rk h Q') then 1 else 0
  no5 : ∀ P H, JM fun h Q' => if ¬ Excl Q' ∧ ¬ PassNo5 P H Q' (candRec rk h Q') then 1 else 0
  tr : ∀ (c : Case) (t : ℝ), JM (trR rk c t)
  lev : ∀ (c : Case) (j : ℕ), JM fun h Q' => er (∑ T ∈ tilesAt j, (Q'.s / 2 ^ j) ^ 3 * hfun (|Fc rk c.P h Q' T| / (Q'.s / 2 ^ j) ^ 2))
  wt : ∀ (c : Case) (w : Wit), PotOkM c.P.ε₀ c.Φ → ∀ k (ev : Fin k → FreeEvent), Measurable fun ts : Fin k → ℝ =>
    weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) ts ev
theorem padm_meas (hm : MeasOk rk) (P H) (F : Flag) (Q lam G) (k : ℕ) (ev : Fin k → FreeEvent) :
    Measurable fun ts : Fin k → ℝ => F.padm rk P H ⟨Q, lam, G, ⟨k, ts, ev⟩, false⟩ := avg_meas F.cnd (hm.adm P H) Q lam G k ev
theorem prob_meas (hm : MeasOk rk) (P H) (F : Flag) (Q lam G) (k : ℕ) (ev : Fin k → FreeEvent) :
    Measurable fun ts : Fin k → ℝ => F.prob rk P H ⟨Q, lam, G, ⟨k, ts, ev⟩, false⟩ := by
  have h := padm_meas hm P H F Q lam G k ev
  unfold Flag.prob
  cases F.mode <;> simp only
  · exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const
  · exact (measurable_const.sub h).pow_const _
  · exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const ((measurable_const.sub h).pow_const _)
theorem mass_add (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) {f g : FreeList → ℝ≥0∞} (hf : FM f) :
    w.mass rk c (fun fl => f fl + g fl) = w.mass rk c f + w.mass rk c g := by
  unfold Wit.mass Zw ZG kernelF
  rw [← mul_add, ← mul_add, ← ENNReal.tsum_add]
  congr 2
  refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun ev => ?_
  rw [← lintegral_add_left]
  · refine lintegral_congr fun ts => ?_
    ring
  · have hp : Measurable fun ts : Fin k → ℝ => (w.Fl.map fun F => F.prob rk c.P c.H ⟨w.Q, w.wall, w.G, ⟨k, ts, ev⟩, false⟩).prod := by
      induction w.Fl with
      | nil => simp
      | cons F L ih => simp only [List.map_cons, List.prod_cons]; exact (prob_meas hm _ _ F _ _ _ k ev).mul ih
    exact (hm.wt c w hΦ k ev).mul (hp.mul ((he k ev).mul (hf k ev)))
theorem E_add (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) {f g : FreeList → ℝ≥0∞} (hf : FM f) :
    w.E rk c (fun fl => f fl + g fl) = w.E rk c f + w.E rk c g := by
  unfold Wit.E; rw [mass_add hm c w hΦ he hf, ENNReal.add_div]
theorem EC_add (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (r : Cnd) {φ ψ : MHist → Box → ℝ≥0∞} (h : JM φ) :
    w.EC rk c r (fun h Q' => φ h Q' + ψ h Q') = w.EC rk c r φ + w.EC rk c r ψ := by
  unfold Wit.EC
  rw [← E_add hm c w hΦ he (EC_FM h w r)]
  congr 1; funext fl
  exact avg_add r h _ _ _ fl _
theorem mass_swap (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (S : Set ℝ) {F : ℝ → FreeList → ℝ≥0∞}
    (hF : ∀ k (ev : Fin k → FreeEvent), Measurable fun z : (Fin k → ℝ) × ℝ => F z.2 ⟨k, z.1, ev⟩) :
    w.mass rk c (fun fl => ∫⁻ u in S, F u fl) = ∫⁻ u in S, w.mass rk c (F u) := by
  have hW : ∀ k (ev : Fin k → FreeEvent), Measurable fun z : (Fin k → ℝ) × ℝ =>
      weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) z.1 ev *
        ((w.Fl.map fun G => G.prob rk c.P c.H ⟨w.Q, w.wall, w.G, ⟨k, z.1, ev⟩, false⟩).prod * (w.ev ⟨k, z.1, ev⟩ * F z.2 ⟨k, z.1, ev⟩)) := by
    intro k ev
    have hp : Measurable fun ts : Fin k → ℝ => (w.Fl.map fun F => F.prob rk c.P c.H ⟨w.Q, w.wall, w.G, ⟨k, ts, ev⟩, false⟩).prod := by
      induction w.Fl with
      | nil => simp
      | cons F L ih => simp only [List.map_cons, List.prod_cons]; exact (prob_meas hm _ _ F _ _ _ k ev).mul ih
    exact ((hm.wt c w hΦ k ev).comp measurable_fst).mul ((hp.comp measurable_fst).mul (((he k ev).comp measurable_fst).mul (hF k ev)))
  unfold Wit.mass Zw ZG kernelF
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 2
  rw [lintegral_tsum]
  · refine tsum_congr fun k => ?_
    rw [lintegral_tsum]
    · refine tsum_congr fun ev => ?_
      rw [← lintegral_lintegral_swap (hW k ev).aemeasurable]
      refine lintegral_congr fun ts => ?_
      have h1 : Measurable fun u : ℝ => F u ⟨k, ts, ev⟩ := (hF k ev).comp (by fun_prop : Measurable fun u : ℝ => (ts, u))
      simp only [← mul_assoc]
      rw [lintegral_const_mul _ h1]
    · intro ev; exact (Measurable.lintegral_prod_left' (hW k ev)).aemeasurable
  · intro k; exact (Measurable.ennreal_tsum fun ev => Measurable.lintegral_prod_left' (hW k ev)).aemeasurable
/-- Lemma B.8, (B16) (l. 735): `g^{-|m|}𝒵 ≤ exp{C|Q| - (Λ-C)k}`; without the factor for unrestricted walls. Here with `Λ ≥ Λ₀`, `|b| ≤ 1`. -/
def Need_B_8 (rk : RankRule) (X : Fixd) : Prop := ∃ C > 0, ∃ Λ₀, ∀ (c : Case) (w : Wit) Cb, SPrior rk X c → 1 ≤ c.D → Λ₀ ≤ c.Λ → n3 w.b ≤ 1 → WitOk rk w c Cb →
  logZ (w.free1.mass rk c fun _ => 1) + (if w.adm then (Hm c.Hact w.m : EReal) else 0) ≤ ((C * c.D ^ 3 : ℝ) : EReal)
/-- Lemma B.3(1)–(3) (l. 673) for one cut: the record that a history with allowed labels induces on a candidate that is not excluded is geometrically
consistent (inner ends and cap slots inside the candidate, half-actions on the outer layers). It presupposes a rank rule with
`RankOk` (slots `l ≤ M_u`); for an arbitrary `rk` it is false. -/
def Need_WF (rk : RankRule) : Prop := ∀ (c : Case) (w : Wit) Cb, WitOk rk w c Cb → CapBase w.G → ∀ fl : FreeList, (∀ i, (fl.2.2 i).ok w.Q.sites) →
  ∀ ph x u v, 2 ≤ u → PassNo5 c.P c.H (cand ph x u v) (candRec rk (w.h fl) (cand ph x u v)) → WellFormed (cand ph x u v) (candRec rk (w.h fl) (cand ph x u v))
/-- eventual size facts along a sequence -/
theorem sizes (hX : FixOk X) {c : ℕ → Case} (hc : Sq rk X c) : ∀ᶠ n in atTop, 256 ≤ (c n).D ∧ 0 < (c n).T ∧ (c n).T ≤ (c n).D ^ 3 ∧ (c n).a ≤ 1 ∧ |(c n).P.p| ≤ |X.pst| + X.Cst := by
  filter_upwards [hc.top.eventually_ge_atTop 256] with n hD
  have h1 : 1 ≤ (c n).D := by linarith
  have h0 : 0 < (c n).D := by linarith
  have ha := amp_pos (c n).P (c n).H h0
  have ha1 := amp_le_one hX (hc.pri n).same (c n).H h1
  have hp := (hc.pri n).std.2.2
  have hε : (c n).P.ε₀ ≤ 1 := (hc.pri n).par.2.2.2.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (c n).Λ]))
  have hC := hX.pos.2.2.2.2.2.2.2.1
  refine ⟨hD, by unfold Case.T TT; positivity, ?_, ha1, ?_⟩
  · unfold Case.T TT
    calc _ ≤ 1 * (c n).D ^ 3 := by gcongr; nlinarith
      _ = _ := one_mul _
  · have h2 := abs_sub_abs_le_abs_sub (c n).P.p X.pst
    nlinarith
set_option maxHeartbeats 1000000 in
/-- Lemma F.18 from Lemma B.8. (The text cites P+ for the upper bound; the crude bound (B16) is enough, as `m_r ≫ D³`.) -/
theorem F_18_cite (hX : FixOk X) (h8 : Need_B_8 rk X) : F_18v rk X := by
  obtain ⟨C, hC, Λ₀, h8⟩ := h8
  intro Cb CA
  refine ⟨max 1 Λ₀, fun cρ _ ℓ md c w gg hw e he hev η' hη => ?_⟩
  have hq := hw.sq.old
  have hγ : X.P₀.γ < 1 / 2 := hX.g2
  have hK : (0 : ℝ) < X.P₀.K := by have := hX.kk.2.1; exact_mod_cast (by omega : 0 < X.P₀.K)
  set k2 : ℝ := 2 * (X.P₀.K : ℝ) ^ 2 with hk2
  have hk2p : 0 < k2 := by positivity
  set β := 3 - 2 * X.P₀.γ with hβ
  set A0 := C + (|X.pst| + X.Cst) * (9 / 4) + |CA| with hA0
  have hl2 := Real.log_pos one_lt_two
  have hc0 : 0 < Real.log 2 * ((k2 ^ β)⁻¹) ^ 2 / 2 := by positivity
  filter_upwards [sizes hX hq, (hyp_a hq hX).eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / (|Cb| + 1) by positivity)),
    hq.top.eventually (small_pow (show (3 : ℝ) < β + β by linarith) A0 hc0),
    hq.top.eventually (small_pow (show (0 : ℝ) < β + β by linarith) (Real.log (1 / η')) hc0)] with n ⟨hD, hT0, hT, ha1, hp⟩ hab hs1 hs2
  have h0 : 0 < (c n).D := by linarith
  have hP := (hq.pri n).same
  have hok := hw.ok n
  have hb : n3 (w n).b ≤ 1 := by
    have ha0 : 0 ≤ (c n).a := (amp_pos _ _ h0).le
    replace hab : dist (c n).a 0 < 1 / (|Cb| + 1) := hab
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ha0, lt_div_iff₀ (by positivity)] at hab
    refine hok.fld.trans ?_
    nlinarith [le_abs_self Cb]
  have hΛ : Λ₀ ≤ (c n).Λ := by
    have h1 := (hw.sq.pri n).df
    have h2 := (hq.pri n).par
    have : (c n).Df ≤ (c n).Df ^ 4 := le_self_pow₀ h2.1 (by norm_num)
    linarith [le_max_right 1 Λ₀, h2.2.1]
  have hup := h8 (c n) (w n) Cb (hq.pri n) (by linarith) hΛ hb hok
  have hMZ : (w n).mass rk (c n) (fun _ => 1) ≤ (w n).free1.mass rk (c n) fun _ => 1 := by
    unfold Wit.mass Zw ZG kernelF Wit.free1
    refine mul_le_mul_left' (mul_le_mul_left' (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => ?_) _) _
    exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_right' (hok.ev1 _) _) _) _
  have hr := ratio_le (h := if (w n).adm then Hm (c n).Hact (w n).m else 0) (by
      have h := hok.big; by_cases ha : (w n).adm = true
      · rw [if_pos ha] at h ⊢; exact_mod_cast h
      · rw [if_neg ha] at h ⊢; exact_mod_cast h) (by
      by_cases ha : (w n).adm = true
      · rw [if_pos ha] at hup ⊢; exact hup
      · rw [if_neg ha] at hup ⊢; exact_mod_cast hup) hMZ
  obtain ⟨hM0, hZT, hZM⟩ := hr
  have hMT := ne_top_of_le_ne_top hZT hMZ
  set m := ⌈TT (c n).P (c n).H (e n).r ^ 2⌉₊
  set a : ℝ≥0∞ := (1 / 2) ^ m with ha
  have hat : a ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  -- the part with many admitted placements
  have hpart : (w n).mass rk (c n) (fun fl => if 1 / 2 ≤ (e n).padm rk (c n).P (c n).H ((w n).h fl) then 1 else 0) ≤
      a * (w n).free1.mass rk (c n) fun _ => 1 := by
    rw [← mass_const (c n) (w n).free1 hat]
    unfold Wit.mass Zw ZG kernelF Wit.free1
    refine mul_le_mul_left' (mul_le_mul_left' (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => ?_) _) _
    refine mul_le_mul_left' (mul_le_mul_left' ?_ _) _
    simp only [one_mul]
    split
    · rename_i hh; rw [mul_one, hev]; exact prob_half _ _ _ _ hh
    · simp
  have h3 : (w n).E rk (c n) (fun fl => if 1 / 2 ≤ (e n).padm rk (c n).P (c n).H ((w n).h fl) then 1 else 0) ≤
      a * er (Real.exp (C * (c n).D ^ 3 - ((c n).P.p * (w n).Q.vol - (w n).B))) := by
    unfold Wit.E
    rw [ENNReal.div_le_iff hM0 hMT, mul_assoc]
    exact hpart.trans (mul_le_mul_left' hZM _)
  refine h3.trans ?_
  have hae : a = er (Real.exp (-(m * Real.log 2))) := by
    have h2 : (1 / 2 : ℝ≥0∞) = er (1 / 2) := by
      have := er_frac 2 (by norm_num); push_cast at this; exact this.symm
    rw [ha, h2, ← ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [mul_comm, ← neg_mul, ← Real.log_inv, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]; norm_num
  rw [hae, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.le_log_iff_exp_le hη]
  -- sizes
  have hvol := cube_vol hok.cube.1 (by rw [hok.cube.2]; exact hD)
  rw [hok.cube.2] at hvol
  have hpv : -((|X.pst| + X.Cst) * (9 / 4) * (c n).D ^ 3) ≤ (c n).P.p * (w n).Q.vol := by
    have h1 : |(c n).P.p * (w n).Q.vol| ≤ (|X.pst| + X.Cst) * (9 / 4 * (c n).D ^ 3) := by
      rw [abs_mul, abs_of_nonneg hvol.1]; exact mul_le_mul hp hvol.2 hvol.1 ((abs_nonneg _).trans hp)
    have := (abs_le.1 h1).1; linarith
  have hBT : (w n).B ≤ |CA| * (c n).D ^ 3 := by
    have h1 := hw.small n
    have hg0 : 0 ≤ gg n := by
      have hg := hw.gauge
      cases md with
      | free => exact (hg n).2.ge
      | zero => rw [(hg.2 n).2.2]; exact ENNReal.toReal_nonneg
      | top => exact (hg n).2.2.ge
      | pos =>
        rw [(hg.2 n).2.2.2]
        have : 0 ≤ (c n).a := (amp_pos _ _ h0).le
        positivity
    unfold Wit.A at h1
    have e1 : (w n).B ≤ CA * (c n).T := by
      have a1 : 0 ≤ n3 (w n).b ^ 2 * (c n).D ^ 3 := by positivity
      have a2 : 0 ≤ (c n).D ^ (2 + (c n).P.σ) := by positivity
      linarith [le_max_left (w n).B 0]
    calc _ ≤ CA * (c n).T := e1
      _ ≤ |CA| * (c n).T := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have hm : ((k2 ^ β)⁻¹) ^ 2 * (c n).D ^ (β + β) ≤ m := by
    have hre := (he n).2.2.2.2
    rw [hP.2.2.2.2.2.2.2.2.2] at hre
    have hr1 : (c n).D / k2 ≤ (e n).r := by rw [div_le_iff₀ hk2p]; linarith
    have hrp : 0 < (e n).r := lt_of_lt_of_le (by positivity) hr1
    obtain ⟨t1, t2⟩ := TT_mono_top (c n).P (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (c n).H hrp
    rw [hP.2.1] at t2
    have h5 : ((c n).D / k2) ^ β ≤ TT (c n).P (c n).H (e n).r := by
      refine le_trans ?_ (t2 ▸ t1)
      exact Real.rpow_le_rpow (by positivity) hr1 (by linarith)
    have h6 : (((c n).D / k2) ^ β) ^ 2 ≤ m := (pow_le_pow_left₀ (by positivity) h5 2).trans (Nat.le_ceil _)
    refine le_trans (le_of_eq ?_) h6
    rw [Real.div_rpow h0.le hk2p.le, Real.rpow_add h0]; field_simp
  have hm' := mul_le_mul_of_nonneg_left hm hl2.le
  have e3 : (c n).D ^ (3 : ℝ) = (c n).D ^ 3 := by exact_mod_cast Real.rpow_natCast (c n).D 3
  rw [e3] at hs1
  rw [Real.rpow_zero, mul_one, one_div, Real.log_inv] at hs2
  have : A0 * (c n).D ^ 3 = C * (c n).D ^ 3 + (|X.pst| + X.Cst) * (9 / 4) * (c n).D ^ 3 + |CA| * (c n).D ^ 3 := by rw [hA0]; ring
  have hxx : Real.log 2 * (((k2 ^ β)⁻¹) ^ 2 * (c n).D ^ (β + β)) = Real.log 2 * ((k2 ^ β)⁻¹) ^ 2 / 2 * (c n).D ^ (β + β) + Real.log 2 * ((k2 ^ β)⁻¹) ^ 2 / 2 * (c n).D ^ (β + β) := by ring
  linarith
theorem mass_ok (hX : FixOk X) (h8 : Need_B_8 rk X) : ∃ Λ₀, ∀ Cb CA cρ ℓ md c w gg, WSqv rk X (max 1 Λ₀) Cb CA cρ ℓ md c w gg →
    ∀ᶠ n in atTop, (w n).mass rk (c n) (fun _ => 1) ≠ 0 ∧ (w n).mass rk (c n) (fun _ => 1) ≠ ⊤ := by
  obtain ⟨C, hC, Λ₀, h8⟩ := h8
  refine ⟨Λ₀, fun Cb CA cρ ℓ md c w gg hw => ?_⟩
  have hq := hw.sq.old
  filter_upwards [sizes hX hq, (hyp_a hq hX).eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / (|Cb| + 1) by positivity))] with n ⟨hD, _⟩ hab
  have h0 : 0 < (c n).D := by linarith
  have hok := hw.ok n
  have hb : n3 (w n).b ≤ 1 := by
    have ha0 : 0 ≤ (c n).a := (amp_pos _ _ h0).le
    replace hab : dist (c n).a 0 < 1 / (|Cb| + 1) := hab
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ha0, lt_div_iff₀ (by positivity)] at hab
    refine hok.fld.trans ?_
    nlinarith [le_abs_self Cb]
  have hΛ : Λ₀ ≤ (c n).Λ := by
    have h1 := (hw.sq.pri n).df
    have h2 := (hq.pri n).par
    have : (c n).Df ≤ (c n).Df ^ 4 := le_self_pow₀ h2.1 (by norm_num)
    linarith [le_max_right 1 Λ₀, h2.2.1]
  have hup := h8 (c n) (w n) Cb (hq.pri n) (by linarith) hΛ hb hok
  have hMZ : (w n).mass rk (c n) (fun _ => 1) ≤ (w n).free1.mass rk (c n) fun _ => 1 := by
    unfold Wit.mass Zw ZG kernelF Wit.free1
    refine mul_le_mul_left' (mul_le_mul_left' (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => ?_) _) _
    exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_right' (hok.ev1 _) _) _) _
  obtain ⟨h1, h2, _⟩ := ratio_le (h := if (w n).adm then Hm (c n).Hact (w n).m else 0) (by
      have h := hok.big; by_cases ha : (w n).adm = true
      · rw [if_pos ha] at h ⊢; exact_mod_cast h
      · rw [if_neg ha] at h ⊢; exact_mod_cast h) (by
      by_cases ha : (w n).adm = true
      · rw [if_pos ha] at hup ⊢; exact hup
      · rw [if_neg ha] at hup ⊢; exact_mod_cast hup) hMZ
  exact ⟨h1, ne_top_of_le_ne_top h2 hMZ⟩
set_option maxHeartbeats 1000000 in
/-- F.17, last claim, from the first claim, (F28) with `t̄ = 1`, Lemma B.3 and Lemma B.8 (finite mass). -/
theorem F_17c_cite (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (ha : F_17av rk X) (hb : F_17bv rk X) : F_17cv rk X := by
  classical
  obtain ⟨Λ₀, hmass⟩ := mass_ok hX h8
  intro Cb CA c₀ κ₀ hc₀ hκ₀
  obtain ⟨Da, ha⟩ := ha Cb CA c₀ κ₀ hc₀ hκ₀
  obtain ⟨Db, hb⟩ := hb Cb CA c₀ κ₀ hc₀ hκ₀
  refine ⟨max (max 1 Λ₀) (max Da Db), fun cρ hcρ ℓ md c w gg hw hA e he => ?_⟩
  obtain ⟨C, hC, hb⟩ := hb cρ hcρ ℓ
  have low : ∀ {D' : ℝ}, D' ≤ max (max 1 Λ₀) (max Da Db) → WSqv rk X D' Cb CA cρ ℓ md c w gg := fun h =>
    ⟨⟨hw.sq.old, fun n => ⟨(hw.sq.pri n).old, (hw.sq.pri n).F, h.trans (hw.sq.pri n).df⟩⟩, hw.rng, hw.ok, hw.capb, hw.evm, hw.lim, hw.gauge, hw.small⟩
  have hq := hw.sq.old
  have hs := hX.g11
  have hK : (0 : ℝ) < X.P₀.K := by have := hX.kk.2.1; exact_mod_cast (by omega : 0 < X.P₀.K)
  have hκd : 0 < X.κd := hX.g8.1
  have he4 : 0 < e / (8 * C) := by positivity
  filter_upwards [hmass _ _ _ _ _ _ _ _ (low (le_max_left _ _)), ha cρ hcρ ℓ md c w gg (low ((le_max_left _ _).trans (le_max_right _ _))) (e / 2) (half_pos he),
    hb md c w gg (low ((le_max_right _ _).trans (le_max_right _ _))), sizes hX hq, hA.eventually_lt_const he4,
    hq.top.eventually ((tendsto_rpow_neg_atTop (half_pos hκd)).eventually_lt_const he4),
    hq.top.eventually (small_pow (show 2 + 2 * X.P₀.σ < 3 - 2 * X.P₀.γ by linarith) 1 he4), hq.top.eventually_ge_atTop (2 * (2 * (X.P₀.K : ℝ) ^ 2))]
    with n ⟨hM0, hMT⟩ ha hb ⟨hD, hT0, _⟩ hA1 hk1 hT1 hDK
  intro r hr
  obtain ⟨hr1, hr2⟩ := ha r hr
  have hP := (hq.pri n).same
  have h0 : 0 < (c n).D := by linarith
  have hr3 := hb r hr 1 one_pos le_rfl
  have hΦ := (hq.pri n).c11
  have hKn : (c n).P.K = X.P₀.K := hP.2.2.2.2.2.2.2.2.2
  have hrr : 2 ≤ r.r := by
    refine le_trans ?_ hr.1; rw [hKn, le_div_iff₀ (by positivity)]; exact hDK
  have hside : ∀ u ∈ r.sides, 2 ≤ u := by
    intro u hu; unfold Cnd.sides at hu; split at hu
    · exact hrr.trans hu.1
    · rw [Set.mem_singleton_iff.1 hu]; exact hrr
  set adm : MHist → Box → ℝ≥0∞ := fun h Q' => if Admitted (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0 with hadm
  set bad : MHist → Box → ℝ≥0∞ := fun h Q' => if ¬ Excl Q' ∧ ¬ PassNo5 (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0 with hbad
  set ex : MHist → Box → ℝ≥0∞ := fun _ Q' => if Excl Q' then 1 else 0 with hex
  have key : (1 : ℝ≥0∞) ≤ (w n).EC rk (c n) r (fun h Q' => adm h Q' + (bad h Q' + (trR rk (c n) 1 h Q' + ex h Q'))) := by
    have e1 : (w n).E rk (c n) (fun _ => r.avg fun _ => 1) = 1 := by
      rw [avg_const r (by linarith) (lt_of_lt_of_le hκ₀ hr.2.2.2.1) hr.2.2.1]; exact E_const _ _ hM0 hMT ENNReal.one_ne_top
    rw [← e1]
    unfold Wit.EC Wit.E
    refine ENNReal.div_le_div_right (mass_mono' _ _ fun fl hfl => avg_mono' r fun ph u hu v => ?_) _
    by_cases a1 : Excl (cand ph r.x u v)
    · simp only [hex, if_pos a1]; exact le_add_left (le_add_left (le_add_left le_rfl))
    by_cases a2 : PassNo5 (c n).P (c n).H (cand ph r.x u v) (candRec rk ((w n).h fl) (cand ph r.x u v))
    · by_cases a3 : Admitted (c n).P (c n).H (cand ph r.x u v) (candRec rk ((w n).h fl) (cand ph r.x u v))
      · simp only [hadm, if_pos a3]; exact le_self_add
      · have hwf' := hwf (c n) (w n) Cb (hw.ok n) (hw.capb n) fl hfl ph r.x u v (hside u hu) a2
        have := trace_of_fail (c n) _ _ (show (0 : ℝ) ≤ u by linarith [hside u hu]) hwf' a2 a3
        exact le_add_left (le_add_left (le_add_right this))
    · simp only [hbad, if_pos (And.intro a1 a2)]; exact le_add_left le_self_add
  have hev := hw.evm n
  rw [EC_add hm _ _ hΦ hev r (hm.adm _ _), EC_add hm _ _ hΦ hev r (hm.no5 _ _), EC_add hm _ _ hΦ hev r (hm.tr _ _)] at key
  have hexE : (w n).EC rk (c n) r ex ≤ er (1 / 20) := by
    have h20 : er (1 / 20) = 1 / 20 := by
      have := er_frac 20 (by norm_num); push_cast at this; exact this
    have : (w n).EC rk (c n) r ex = r.avg fun Q' => if Excl Q' then 1 else 0 := by
      unfold Wit.EC; exact E_const _ _ hM0 hMT (ne_top_of_lt hr1)
    rw [this, h20]; exact hr1.le
  have htr : (w n).EC rk (c n) r (trR rk (c n) 1) ≤ er (e / 2) := by
    refine le_trans (E_mono _ _ fun fl => avg_mono r fun Q' => le_of_eq ?_) (hr3.trans (ENNReal.ofReal_le_ofReal ?_))
    · unfold trR; congr
    · rw [Real.one_rpow, one_mul]
      have b1 : Ahat X (c n) (w n) (gg n) / (c n).T = (w n).A (c n) (gg n) / (c n).T + (c n).D ^ (-(X.κd) / 2) := by
        unfold Ahat; field_simp
      have b2 : (c n).D ^ (2 + 2 * (c n).P.σ) / (c n).T ≤ e / (8 * C) := by
        rw [div_le_iff₀ hT0]
        obtain ⟨t1, t2⟩ := TT_mono_top (c n).P (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (c n).H h0
        rw [hP.2.1] at t2
        rw [hP.2.2.1]
        rw [one_mul] at hT1
        refine hT1.trans (mul_le_mul_of_nonneg_left ?_ he4.le)
        rw [← t2]; exact t1
      rw [b1]
      have hk1' : (c n).D ^ (-(X.κd) / 2) < e / (8 * C) := by rw [neg_div]; exact hk1
      have : C * ((w n).A (c n) (gg n) / (c n).T + (c n).D ^ (-(X.κd) / 2) + (c n).D ^ (2 + 2 * (c n).P.σ) / (c n).T) ≤ C * (4 * (e / (8 * C))) := by
        gcongr; linarith
      refine this.trans (le_of_eq ?_); field_simp; norm_num
  by_cases hXt : (w n).EC rk (c n) r adm = ⊤
  · rw [hXt]; exact le_top
  have k2 : (1 : ℝ≥0∞) ≤ er (((w n).EC rk (c n) r adm).toReal + (e / 2 + (e / 2 + 1 / 20))) := by
    rw [er_add ENNReal.toReal_nonneg (by positivity), er_toReal hXt, er_add (by positivity) (by positivity), er_add (by positivity) (by positivity)]
    exact key.trans (add_le_add le_rfl (add_le_add hr2 (add_le_add htr hexE)))
  rw [ENNReal.one_le_ofReal] at k2
  exact ENNReal.ofReal_le_of_le_toReal (by linarith)
set_option maxHeartbeats 1000000 in
/-- Proposition F.19 (sequences, constant uniform) from F.17 (last claim), F.18 and Lemma B.8. The proof is that of the text; the two conditions
`r ≤ D/K` and `2r ≤ D/K` of a fixed or random side are both used. No lower bound at side `D` enters. -/
theorem F_19_cite (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (h17 : F_17cv rk X) (h18 : F_18v rk X) : F_19v rk X := by
  classical
  obtain ⟨Λ₀, hmass⟩ := mass_ok hX h8
  obtain ⟨Da, h17⟩ := h17 0 (1 + 1) (1 / 16) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Db, h18⟩ := h18 0 (1 + 1)
  by_contra hcon
  unfold F_19v at hcon
  push_neg at hcon
  set Df0 := max (max 1 Λ₀) (max Da Db) with hDf0
  have hs := hX.g11
  have hδ : 0 < X.P₀.δ := by unfold Params.δ; linarith [hX.g11.1]
  have hbig : ∀ᶠ D : ℝ in atTop, 2 ^ 14 ≤ D ∧ D ^ (-X.P₀.δ) < 1 ∧ 1 * D ^ (2 + X.P₀.σ) ≤ 1 * D ^ (3 - 2 * X.P₀.γ) :=
    (eventually_ge_atTop _).and (((tendsto_rpow_neg_atTop hδ).eventually_lt_const one_pos).and (small_pow (by linarith) 1 one_pos))
  have pick : ∀ k : ℕ, ∃ C : Case, ((k : ℝ) + 1 ≤ C.D ∧ 2 ^ 14 ≤ C.D ∧ C.D ^ (-X.P₀.δ) < 1 ∧ 1 * C.D ^ (2 + X.P₀.σ) ≤ 1 * C.D ^ (3 - 2 * X.P₀.γ)) ∧
      SPriorv rk X Df0 C ∧ B9 C.P C.D C.H C.Hact ∧ C.H = ⊤ ∧ ¬ F29at rk C (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨c, hc, hH, hf⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity) Df0
    have hf' : ∃ᶠ n in atTop, ¬ F29at rk (c n) (1 / ((k : ℝ) + 1)) := not_eventually.1 hf
    obtain ⟨n, h1, h2, h3⟩ := (hf'.and_eventually ((hc.old.top.eventually_ge_atTop ((k : ℝ) + 1)).and (hc.old.top.eventually hbig))).exists
    exact ⟨c n, ⟨h2, h3⟩, hc.pri n, hc.old.rate n, hH n, h1⟩
  choose c hcD hcP hcR hcH hcF using pick
  have hdat : ∀ k, ∃ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag), Q.IsCube ∧ Q.s = (c k).D ∧
      Unrestr Q lam ∧ ExtOk ext Q lam ∧ GraphOk Q G ∧ CapBase G ∧ (∀ i, (c k).Λ - (c k).D ^ (-(c k).P.δ) ≤ (G.edge i).charge) ∧
      FlagsOk (c k).P (c k).r₀ (c k).D Q Fl ∧ ExtraOkv (c k) Q ((c k).D / 8) e ∧ 2 * (c k).P.K * e.r ≤ (c k).D ∧
      ¬ upper (Zw rk (c k).P 0 0 (c k).Φ ext Q lam G ⊤ Fl fun fl => e.prob rk (c k).P ⊤ ⟨Q, lam, G, fl, false⟩)
        ((c k).P.p * Q.vol - 1 / ((k : ℝ) + 1) * (c k).T) := by
    intro k
    have := hcF k
    unfold F29at at this
    push_neg at this
    obtain ⟨Q, lam, ext, G, Fl, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := this
    exact ⟨Q, lam, ext, G, Fl, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  choose Q lam ext G Fl e q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 using hdat
  have htop : Tendsto (fun k => (c k).D) atTop atTop :=
    tendsto_atTop_mono (fun k => (hcD k).1) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hD1 : ∀ k, 1 ≤ (c k).D := fun k => by have := (hcD k).2.1; norm_num at this; linarith
  have hq : Sq rk X c := ⟨htop, fun k => (hcP k).old, hcR, fun k => by rw [hcH k]; exact ENNReal.top_ne_zero⟩
  have hT : ∀ k, (c k).D ^ (3 - 2 * X.P₀.γ) ≤ (c k).T := by
    intro k
    have hP := (hcP k).old.same
    obtain ⟨t1, t2⟩ := TT_mono_top (c k).P (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (c k).H (by linarith [hD1 k] : 0 < (c k).D)
    rw [hP.2.1] at t2; rw [← t2]; exact t1
  have hT0 : ∀ k, 0 < (c k).T := fun k => lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hD1 k]) _) (hT k)
  let w : ℕ → Wit := fun k => ⟨Q k, lam k, ext k, G k, Fl k, 0, fun fl => (e k).prob rk (c k).P (c k).H ⟨Q k, lam k, G k, fl, false⟩,
    1 / ((k : ℝ) + 1) * (c k).T, false⟩
  have hn0 : n3 (0 : Fin 3 → ℝ) = 0 := by simp [n3]
  have hAct : ∀ k, (c k).Hact = ⊤ := by
    intro k
    have h := (hcR k).1
    rw [hcH k, same_δ (hcP k).old.same, ENNReal.mul_top] at h
    · exact top_le_iff.1 h
    · have := (hcD k).2.2.1
      have h2 : 0 < 1 - (c k).D ^ (-X.P₀.δ) := by linarith
      exact (ENNReal.ofReal_pos.2 h2).ne'
  have hg0 : ∀ k, (c k).g = 0 := fun k => by unfold Case.g gOf; rw [if_pos (hAct k)]
  have hA : ∀ k, (w k).A (c k) 0 = 1 / ((k : ℝ) + 1) * (c k).T + (c k).D ^ (2 + X.P₀.σ) := by
    intro k
    unfold Wit.A
    show max (1 / ((k : ℝ) + 1) * (c k).T) 0 + n3 (0 : Fin 3 → ℝ) ^ 2 * _ + _ + 0 = _
    have := hT0 k
    rw [hn0, max_eq_left (by positivity), (hcP k).old.same.2.2.1]; ring
  have hmassw : ∀ k, (w k).mass rk (c k) (fun _ => 1) = Zw rk (c k).P 0 0 (c k).Φ (ext k) (Q k) (lam k) (G k) ⊤ (Fl k)
      fun fl => (e k).prob rk (c k).P ⊤ ⟨Q k, lam k, G k, fl, false⟩ := by
    intro k
    unfold Wit.mass
    show Zw rk (c k).P (c k).g 0 (c k).Φ (ext k) (Q k) (lam k) (G k) (c k).H (Fl k)
      (fun fl => (e k).prob rk (c k).P (c k).H ⟨Q k, lam k, G k, fl, false⟩ * 1) = _
    rw [hg0 k, hcH k]; simp only [mul_one]
  have hdD : ∀ k, X.d * (c k).D ≤ (c k).D / 8 := fun k => by nlinarith [hX.dd.2, hD1 k]
  have prob1 : ∀ k h, (e k).prob rk (c k).P (c k).H h ≤ 1 := by
    intro k h
    unfold Flag.prob
    have hp : ∀ m : ℕ, (1 - (e k).padm rk (c k).P (c k).H h) ^ m ≤ 1 := fun m => pow_le_one' tsub_le_self m
    cases (e k).mode <;> simp only
    · split <;> simp
    · exact hp _
    · split
      · exact le_rfl
      · exact hp _
  have hwq : ∀ {D' : ℝ}, D' ≤ Df0 → WSqv rk X D' 0 (1 + 1) 1 ⊤ .free c w fun _ => 0 := by
    intro D' hD'
    refine ⟨⟨hq, fun k => ⟨(hcP k).old, (hcP k).F, hD'.trans (hcP k).df⟩⟩, fun k => by unfold Range; rw [hcH k]; exact le_top, fun k => ?_, q6, ?_, ?_,
      fun k => ⟨rfl, rfl⟩, fun k => ?_⟩
    · refine ⟨⟨q1 k, q2 k⟩, by show n3 (0 : Fin 3 → ℝ) ≤ _; rw [hn0, zero_mul], q5 k, q7 k, q8 k, q4 k, fun fl => prob1 k _, ?_, ?_⟩
      · exact q3 k
      · have := q11 k
        unfold upper at this
        rw [hmassw k]
        show _ ≤ _ + (0 : EReal)
        rw [add_zero]
        exact (not_le.1 this).le
    · intro n k ev; exact prob_meas hm _ _ _ _ _ _ k ev
    · have : (fun n => (c n).lam) = fun _ => ⊤ := by
        funext k; unfold Case.lam; rw [hAct k, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
      rw [this]; exact tendsto_const_nhds
    · rw [hA k]
      have h1 := (hcD k).2.2.2
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have := hT k; have := hT0 k
      nlinarith
  have hAT : Tendsto (fun k => (w k).A (c k) 0 / (c k).T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + (c k).D ^ (-(1 - 2 * X.P₀.γ - X.P₀.σ))) atTop (𝓝 (0 + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.add ((tendsto_rpow_neg_atTop (by linarith)).comp htop)
    rw [add_zero] at h1
    refine squeeze_zero (fun k => ?_) (fun k => ?_) h1
    · rw [hA k]; have := hT0 k; have := Real.rpow_nonneg (by linarith [hD1 k] : 0 ≤ (c k).D) (2 + X.P₀.σ); positivity
    · rw [hA k, add_div, mul_div_assoc, div_self (hT0 k).ne', mul_one]
      gcongr
      have h0 : 0 < (c k).D := by linarith [hD1 k]
      refine (div_le_div_of_nonneg_left (Real.rpow_nonneg h0.le _) (Real.rpow_pos_of_pos h0 _) (hT k)).trans (le_of_eq ?_)
      rw [← Real.rpow_sub h0]; congr 1; ring
  have hK : ∀ k, (c k).P.K = X.P₀.K := fun k => (hcP k).old.same.2.2.2.2.2.2.2.2.2
  have hK256 : (256 : ℝ) ≤ X.P₀.K := by exact_mod_cast hX.kk.2.1
  have f17 := h17 1 one_pos ⊤ .free c w (fun _ => 0) (hwq ((le_max_left _ _).trans (le_max_right _ _))) hAT (1 / 100) (by norm_num)
  have f18 := h18 1 one_pos ⊤ .free c w (fun _ => 0) (hwq ((le_max_right _ _).trans (le_max_right _ _))) e (fun k => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := q9 k
      refine ⟨a1, ?_, a3, a4, a5⟩
      intro y hy; exact a2 ⟨hy.1.trans (hdD k), hy.2.1.trans (hdD k), hy.2.2.trans (hdD k)⟩) (fun _ _ => rfl) (1 / 100) (by norm_num)
  obtain ⟨k, h1, h2, hM0, hMT⟩ := (f17.and (f18.and (hmass _ _ _ _ _ _ _ _ (hwq (le_max_left _ _))))).exists
  obtain ⟨a1, a2, a3, a4, a5⟩ := q9 k
  have a10 := q10 k
  rw [hK k] at a4 a5 a10
  have h0 : 0 < (c k).D := by linarith [hD1 k]
  have hK0 : (0 : ℝ) < X.P₀.K := by linarith
  have hr0 : 0 < (e k).r := by
    by_contra hh
    have : 2 * (X.P₀.K : ℝ) ^ 2 * (e k).r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hh)
    linarith
  have hsd : ∀ u ∈ (e k).cnd.sides, 0 < u ∧ u ≤ (c k).D / 256 := by
    intro u hu
    have hu' : (e k).r ≤ u ∧ u ≤ 2 * (e k).r := by
      unfold Cnd.sides at hu; split at hu
      · exact hu
      · have : u = (e k).r := hu
        rw [this]; constructor <;> linarith
    refine ⟨lt_of_lt_of_le hr0 hu'.1, ?_⟩
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hrOk : (e k).cnd.Ok (c k).P (c k).D (1 / 16) (1 / 8) (w k).Q := by
    refine ⟨?_, fun u hu => ?_, a1, le_rfl, le_rfl, fun u hu ph v _ hv y hy => ?_⟩
    · rw [hK k, div_le_iff₀ (by positivity)]; show _ ≤ (e k).r * _; linarith
    · have := (hsd u hu).2; linarith
    · exact cand_deep (hcD k).2.1 (hsd u hu).1 (hsd u hu).2 a2 hv hy
  have h3 := h1 (e k).cnd hrOk
  -- half of the placements at most, up to probability `1/100`
  have h4 : (w k).EC rk (c k) (e k).cnd (fun h Q' => if Admitted (c k).P (c k).H Q' (candRec rk h Q') then 1 else 0) ≤ er (1 / 2) + er (1 / 100) := by
    refine le_trans ?_ (add_le_add le_rfl h2)
    have hc : (w k).E rk (c k) (fun _ => er (1 / 2)) = er (1 / 2) := E_const _ _ hM0 hMT ENNReal.ofReal_ne_top
    nth_rewrite 1 [← hc]
    rw [← E_add hm _ _ (hcP k).old.c11 ((hwq le_rfl).evm k) (fun _ _ => measurable_const)]
    refine E_mono _ _ fun fl => ?_
    show (e k).padm rk (c k).P (c k).H ((w k).h fl) ≤ _
    have he2 : er (1 / 2) = 1 / 2 := by have := er_frac 2 (by norm_num); push_cast at this; exact this
    by_cases hp : 1 / 2 ≤ (e k).padm rk (c k).P (c k).H ((w k).h fl)
    · rw [if_pos hp]
      refine le_trans ?_ le_add_self
      have : (e k).cnd.avg (fun Q' => if Admitted (c k).P (c k).H Q' (candRec rk ((w k).h fl) Q') then 1 else 0) ≤ (e k).cnd.avg fun _ => 1 :=
        avg_mono _ fun Q' => by split <;> simp
      rw [avg_const _ hr0 (by show (0 : ℝ) < 1 / 8; norm_num) a1] at this
      exact this
    · rw [if_neg hp, add_zero, he2]; exact (not_le.1 hp).le
  have h5 := h3.trans h4
  rw [← er_add (by norm_num) (by norm_num)] at h5
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h5
  norm_num at this
/-- the printed form of F.19, constants depending on `D_f, Λ, r₀, ε₀`, from the sequence form -/
theorem F_19fix_of_seq (h : F_19v rk X) : F_19fix rk X := by
  obtain ⟨c₁, hc, Df0, h⟩ := h
  refine ⟨Df0, fun Df Λ r₀ ε₀ _ => ⟨c₁, hc, ?_⟩⟩
  by_contra hcon
  push_neg at hcon
  choose c _ _ _ _ hH hA hP hD hF using fun k : ℕ => hcon k
  have hq : Sq rk X c := ⟨tendsto_atTop_mono hD tendsto_natCast_atTop_atTop, fun k => (hP k).old, fun k => ⟨by rw [hA k]; exact le_top, by rw [hH k]; exact le_top⟩,
    fun k => by rw [hH k]; exact ENNReal.top_ne_zero⟩
  obtain ⟨n, hn⟩ := (h c ⟨hq, hP⟩ hH).exists
  exact hF n hn
/-- "fixed or random side": a bound for each side of the range holds for the mean over the side (Tonelli) -/
theorem EC_le_of_at (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (h0 : w.mass rk c (fun _ => 1) ≠ 0)
    (hT : w.mass rk c (fun _ => 1) ≠ ⊤) (r : Cnd) (hr : 0 < r.r) {φ : MHist → Box → ℝ≥0∞} (hφ : JM φ) {B : ℝ≥0∞}
    (h : ∀ u ∈ r.sides, w.EE rk c (r.at u) φ ≤ B) : w.EC rk c r φ ≤ B := by
  unfold Wit.EC Wit.E
  rw [ENNReal.div_le_iff h0 hT]
  have h' : ∀ u ∈ r.sides, w.mass rk c (fun fl => (r.at u).avg fun Q' => φ (w.h fl) Q') ≤ B * w.mass rk c fun _ => 1 := by
    intro u hu; have := h u hu; unfold Wit.EE Wit.E at this; rwa [ENNReal.div_le_iff h0 hT] at this
  haveI : Countable Phase := by
    have : Function.Injective fun p : Phase => (p.o, p.up1, p.up2, p.rev) := by
      rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ hh; simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, rfl, rfl, rfl⟩ := hh; rfl
    exact this.countable
  have hpl : ∀ k (ev : Fin k → FreeEvent) ph, Measurable fun z : (Fin k → ℝ) × ℝ =>
      placeE r.κ z.2 fun v => φ ⟨w.Q, w.wall, w.G, ⟨k, z.1, ev⟩, false⟩ (cand ph r.x z.2 v) := fun k ev ph =>
    placeE_meas (α := Fin k → ℝ) r.κ (hφ w.Q w.wall w.G k ev ph r.x)
  by_cases hb : r.rnd = true
  · have hS : r.sides = Set.Icc r.r (2 * r.r) := by unfold Cnd.sides; rw [if_pos hb]
    have e1 : (fun fl => r.avg fun Q' => φ (w.h fl) Q') =
        fun fl => (er r.r)⁻¹ * ∫⁻ u in Set.Icc r.r (2 * r.r), (r.at u).avg fun Q' => φ (w.h fl) Q' := by
      funext ⟨k, ts, ev⟩
      have hts : ∀ ph, Measurable fun u : ℝ => placeE r.κ u fun v => φ (w.h ⟨k, ts, ev⟩) (cand ph r.x u v) := by
        intro ph
        have h2 := hpl k ev ph
        generalize hg : (fun z : (Fin k → ℝ) × ℝ => placeE r.κ z.2 fun v => φ ⟨w.Q, w.wall, w.G, ⟨k, z.1, ev⟩, false⟩ (cand ph r.x z.2 v)) = g at h2
        have hg' : ∀ u, placeE r.κ u (fun v => φ (w.h ⟨k, ts, ev⟩) (cand ph r.x u v)) = g (ts, u) := fun u => by rw [← hg]; rfl
        simp only [hg']
        exact h2.comp (by fun_prop : Measurable fun u : ℝ => (ts, u))
      unfold Cnd.avg RCand.avg Cnd.at
      simp only [hb, if_true]
      rw [lintegral_tsum fun ph => ((hts ph).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun ph => ?_
      rw [lintegral_const_mul _ (hts ph)]; ring
    have hr' : (er r.r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hr)
    rw [e1]
    have e2 : w.mass rk c (fun fl => (er r.r)⁻¹ * ∫⁻ u in Set.Icc r.r (2 * r.r), (r.at u).avg fun Q' => φ (w.h fl) Q') =
        (er r.r)⁻¹ * w.mass rk c fun fl => ∫⁻ u in Set.Icc r.r (2 * r.r), (r.at u).avg fun Q' => φ (w.h fl) Q' := by
      unfold Wit.mass Zw ZG kernelF
      rw [mul_left_comm (er r.r)⁻¹, mul_left_comm (er r.r)⁻¹]; congr 2
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ev => ?_
      rw [← lintegral_const_mul' _ _ hr']; exact lintegral_congr fun ts => by ring
    rw [e2, mass_swap hm c w hΦ he (Set.Icc r.r (2 * r.r)) (F := fun u fl => (r.at u).avg fun Q' => φ (w.h fl) Q')
      fun k ev => Measurable.ennreal_tsum fun ph => (hpl k ev ph).const_mul _]
    calc _ ≤ (er r.r)⁻¹ * ∫⁻ _ in Set.Icc r.r (2 * r.r), B * w.mass rk c fun _ => 1 :=
          mul_le_mul_left' (setLIntegral_mono' measurableSet_Icc fun u hu => h' u (by rw [hS]; exact hu)) _
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, show 2 * r.r - r.r = r.r by ring, mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel (by simpa using hr) ENNReal.ofReal_ne_top, mul_one]
  · have : (fun fl => r.avg fun Q' => φ (w.h fl) Q') = fun fl => (r.at r.r).avg fun Q' => φ (w.h fl) Q' := by
      funext fl; unfold Cnd.avg RCand.avg Cnd.at; simp only [hb]; rfl
    rw [this]
    exact h' r.r (by unfold Cnd.sides; rw [if_neg hb]; rfl)
theorem EC_sum (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (r : Cnd) (S : Finset ℕ) {φ : ℕ → MHist → Box → ℝ≥0∞}
    (h : ∀ j, JM (φ j)) : w.EC rk c r (fun h Q' => ∑ j ∈ S, φ j h Q') = ∑ j ∈ S, w.EC rk c r (φ j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := EC_cmul (rk := rk) c w r (a := 0) ENNReal.zero_ne_top (fun _ _ => 0)
    simpa using this
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← ih]; exact EC_add hm c w hΦ he r (h j)
theorem gg_nn {Df0 Cb CA cρ : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {c : ℕ → Case} {w : ℕ → Wit} {gg : ℕ → ℝ} (hw : WSqv rk X Df0 Cb CA cρ ℓ md c w gg)
    (hc : 0 < cρ) {n : ℕ} (h0 : 0 < (c n).D) : 0 ≤ gg n := by
  have hg := hw.gauge
  cases md with
  | free => exact (hg n).2.ge
  | zero => rw [(hg.2 n).2.2]; exact ENNReal.toReal_nonneg
  | top => exact (hg n).2.2.ge
  | pos =>
    rw [(hg.2 n).2.2.2]
    have : 0 ≤ (c n).a := (amp_pos _ _ h0).le
    positivity
set_option maxHeartbeats 2000000 in
/-- (F28) of Proposition F.17 from Proposition F.12: "the sum of (F19), with `T_u ≥ c_K T`". For a random side the bound at each side is averaged. -/
theorem F_17b_cite (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (h12 : F_12v rk X) : F_17bv rk X := by
  classical
  obtain ⟨Λ₀, hmass⟩ := mass_ok hX h8
  intro Cb CA c₀ κ₀ hc₀ hκ₀
  obtain ⟨Ca, hCa, D1, h12⟩ := h12 Cb CA c₀ κ₀ hc₀ hκ₀
  refine ⟨max (max 1 Λ₀) D1, fun cρ hcρ ℓ => ?_⟩
  obtain ⟨Cl, hCl, h12⟩ := h12 cρ hcρ ℓ
  have hs := hX.g11
  have hK : (0 : ℝ) < X.P₀.K := by have := hX.kk.2.1; exact_mod_cast (by omega : 0 < X.P₀.K)
  set k2 : ℝ := 2 * (X.P₀.K : ℝ) ^ 2 with hk2
  have hk2p : 0 < k2 := by positivity
  set q : ℝ := (1 / 2) ^ (1 - X.P₀.σ) with hq
  have hσ1 : X.P₀.σ < 1 := by linarith [hX.g1, hX.g11.2.1, hX.g12.2.2, hs.1, hs.2.2.2.2.1]
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hγ : 0 ≤ X.P₀.γ := by linarith [hX.g12.2.2, hs.1, hs.2.2.2.2.1]
  have hθ : 0 ≤ X.P₀.θ₁ := (θ_pos hX).le
  set Cm := max Ca Cl
  have hCm : 0 < Cm := lt_of_lt_of_le hCa (le_max_left _ _)
  have h1q : 0 < 1 - q := by linarith
  refine ⟨k2 ^ 3 * Cm * (1 / (1 - q) + 1), by positivity, fun md c w gg hw => ?_⟩
  have low : ∀ {D' : ℝ}, D' ≤ max (max 1 Λ₀) D1 → WSqv rk X D' Cb CA cρ ℓ md c w gg := fun h =>
    ⟨⟨hw.sq.old, fun n => ⟨(hw.sq.pri n).old, (hw.sq.pri n).F, h.trans (hw.sq.pri n).df⟩⟩, hw.rng, hw.ok, hw.capb, hw.evm, hw.lim, hw.gauge, hw.small⟩
  have hqs := hw.sq.old
  have hlogσ : ∀ᶠ D : ℝ in atTop, Real.log D / Real.log 2 + 1 ≤ D ^ X.P₀.σ := by
    have h1 := (isLittleO_log_rpow_atTop hs.1).bound (show (0 : ℝ) < Real.log 2 / 2 by have := Real.log_pos one_lt_two; positivity)
    filter_upwards [h1, (tendsto_rpow_atTop hs.1).eventually_ge_atTop 2, eventually_gt_atTop 1] with D a1 a2 a3
    have hl2 := Real.log_pos one_lt_two
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg a3.le), abs_of_nonneg (by positivity)] at a1
    have : Real.log D / Real.log 2 ≤ D ^ X.P₀.σ / 2 := by rw [div_le_iff₀ hl2]; linarith
    linarith
  filter_upwards [hmass _ _ _ _ _ _ _ _ (low (le_max_left _ _)), h12 md c w gg (low (le_max_right _ _)), sizes hX hqs, hqs.top.eventually hlogσ,
    hqs.top.eventually_ge_atTop k2] with n ⟨hM0, hMT⟩ h12 ⟨hD, hT0, _⟩ hlog hDk
  intro r hr t ht ht1
  have hP := (hqs.pri n).same
  have hσ : (c n).P.σ = X.P₀.σ := hP.2.2.1
  have hKn : (c n).P.K = X.P₀.K := hP.2.2.2.2.2.2.2.2.2
  have h0 : 0 < (c n).D := by linarith
  have hr0 : 0 < r.r := lt_of_lt_of_le (by rw [hKn]; positivity) hr.1
  have e0 : (fun (h : MHist) (Q' : Box) => @ite _ (Screened (c n).P (c n).H Q'.s) (Classical.propDecidable _) 0 (er (trace rk (c n) t h Q'))) = trR rk (c n) t := by
    funext h Q'; unfold trR; congr
  rw [e0]
  refine EC_le_of_at hm _ _ (hqs.pri n).c11 (hw.evm n) hM0 hMT r hr0 (hm.tr _ _) (fun u hu => ?_)
  have hrO := hr.at hu
  have hu1 : (c n).D / k2 ≤ u := by have := hrO.1; rw [hKn] at this; exact this
  have hu2 : u ≤ (c n).D := hrO.2.1
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hTu := Tu_ge (P := (c n).P) (by rw [hP.2.1]; exact hγ) (by rw [hP.2.2.2.2.1]; exact hθ) hk2p h0 hu1 hu2 (c n).H
  change (c n).T / k2 ^ 3 ≤ _ at hTu
  have hTu0 : 0 < TT (c n).P (c n).H u := lt_of_lt_of_le (by positivity) hTu
  set S := (Finset.range (lastLevel (c n).P.B u + 1)).filter fun j => (1 / 2 : ℝ) ^ j ≤ t
  set Ah := Ahat X (c n) (w n) (gg n)
  have hAh : 0 ≤ Ah := by
    have := gg_nn hw hcρ h0
    show 0 ≤ Ahat X (c n) (w n) (gg n)
    unfold Ahat Wit.A
    have := le_max_right (w n).B 0
    positivity
  set lev : ℕ → MHist → Box → ℝ≥0∞ := fun j h Q' => er (∑ T ∈ tilesAt j, (Q'.s / 2 ^ j) ^ 3 * hfun (|Fc rk (c n).P h Q' T| / (Q'.s / 2 ^ j) ^ 2))
  set aj : ℕ → ℝ := fun j => ((2 : ℝ) ^ j) ^ (c n).P.σ / TT (c n).P (c n).H u with haj
  have haj0 : ∀ j, 0 ≤ aj j := fun j => by simp only [haj]; positivity
  -- pointwise: the trace sum by levels
  have e1 : (w n).EE rk (c n) (r.at u) (trR rk (c n) t) ≤ (w n).EC rk (c n) (r.at u).cnd fun h Q' => ∑ j ∈ S, er (aj j) * lev j h Q' := by
    rw [← RCand.EC_cnd]
    refine E_mono _ _ fun fl => avg_mono' _ fun ph u' hu' v => ?_
    have hu'' : u' = u := hu'
    subst hu''
    unfold trR
    split
    · exact zero_le _
    · rw [trace_levels (c n) t _ _ (show 0 < u' from hu0) (show 0 < TT _ _ u' from hTu0)]; exact le_rfl
  refine e1.trans ?_
  rw [EC_sum hm _ _ (hqs.pri n).c11 (hw.evm n) _ S (φ := fun j h Q' => er (aj j) * lev j h Q') fun j => (hm.lev (c n) j).cmul _]
  -- (F19) for each level
  have e2 : ∀ j ∈ S, (w n).EC rk (c n) (r.at u).cnd (fun h Q' => er (aj j) * lev j h Q') ≤
      er (aj j * (Cm * (u / 2 ^ j / (c n).D * Ah + (c n).D ^ 2 * (u / 2 ^ j) ^ (c n).P.σ))) := by
    intro j hj
    have hj' : j ≤ lastLevel (c n).P.B u := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    rw [EC_cmul _ _ _ ENNReal.ofReal_ne_top, er_mul (haj0 j)]
    refine mul_le_mul_left' ?_ _
    rw [RCand.EC_cnd]
    have h := (h12 (r.at u) j hrO hj').1
    unfold F19 at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change _ * (u / 2 ^ j / (c n).D * Ah + (c n).D ^ 2 * (u / 2 ^ j) ^ (c n).P.σ) ≤ _
    gcongr
    split
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine (Finset.sum_le_sum e2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (haj0 j) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- arithmetic
  have e3 : ∀ j ∈ S, aj j * (Cm * (u / 2 ^ j / (c n).D * Ah + (c n).D ^ 2 * (u / 2 ^ j) ^ (c n).P.σ)) ≤
      k2 ^ 3 * Cm / (c n).T * (q ^ j * Ah + (c n).D ^ (2 + X.P₀.σ)) := by
    intro j _
    have p2 : (0 : ℝ) < 2 ^ j := by positivity
    have pσ : 0 < ((2 : ℝ) ^ j) ^ X.P₀.σ := Real.rpow_pos_of_pos p2 _
    have b1 : aj j ≤ ((2 : ℝ) ^ j) ^ X.P₀.σ * (k2 ^ 3 / (c n).T) := by
      simp only [haj]; rw [hσ, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ pσ.le
      rw [← inv_div]; exact inv_anti₀ (by positivity) hTu
    have b2 : ((2 : ℝ) ^ j) ^ X.P₀.σ * (u / 2 ^ j / (c n).D * Ah) ≤ q ^ j * Ah := by
      have : ((2 : ℝ) ^ j) ^ X.P₀.σ * (1 / 2 ^ j) = q ^ j := by
        rw [hq, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 - X.P₀.σ)) j, ← Real.rpow_mul (by norm_num), mul_comm (1 - X.P₀.σ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast, one_div_pow, Real.rpow_sub (by positivity), Real.rpow_one, one_div ((2 : ℝ) ^ j), Real.inv_rpow p2.le, div_inv_eq_mul, mul_comm]
      have h1 : u / (c n).D ≤ 1 := (div_le_one h0).2 hu2
      calc _ = (((2 : ℝ) ^ j) ^ X.P₀.σ * (1 / 2 ^ j)) * (u / (c n).D * Ah) := by ring
        _ ≤ q ^ j * (1 * Ah) := by rw [this]; gcongr
        _ = _ := by rw [one_mul]
    have b3 : ((2 : ℝ) ^ j) ^ X.P₀.σ * ((c n).D ^ 2 * (u / 2 ^ j) ^ X.P₀.σ) ≤ (c n).D ^ (2 + X.P₀.σ) := by
      rw [Real.div_rpow hu0.le p2.le, Real.rpow_add h0]
      have : (c n).D ^ (2 : ℝ) = (c n).D ^ 2 := by exact_mod_cast Real.rpow_natCast (c n).D 2
      rw [this]
      calc _ = (c n).D ^ 2 * u ^ X.P₀.σ := by field_simp
        _ ≤ _ := by gcongr; exact hs.1.le
    rw [hσ]
    calc _ ≤ ((2 : ℝ) ^ j) ^ X.P₀.σ * (k2 ^ 3 / (c n).T) * (Cm * (u / 2 ^ j / (c n).D * Ah + (c n).D ^ 2 * (u / 2 ^ j) ^ X.P₀.σ)) := by gcongr
      _ = k2 ^ 3 * Cm / (c n).T * (((2 : ℝ) ^ j) ^ X.P₀.σ * (u / 2 ^ j / (c n).D * Ah) + ((2 : ℝ) ^ j) ^ X.P₀.σ * ((c n).D ^ 2 * (u / 2 ^ j) ^ X.P₀.σ)) := by ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum e3).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hσ]
  have c1 : ∑ j ∈ S, q ^ j ≤ t ^ (1 - X.P₀.σ) / (1 - q) := by
    refine geo_tail hq0 hq1 _ _ (fun j hj => ?_) (Real.rpow_nonneg ht.le _)
    rw [hq, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 - X.P₀.σ)) j, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hj (by linarith)
  have c2 : (S.card : ℝ) ≤ (c n).D ^ X.P₀.σ := by
    refine le_trans ?_ hlog
    have h1 : S.card ≤ lastLevel (c n).P.B u + 1 := (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((lastLevel (c n).P.B u : ℕ) : ℝ) ≤ Real.log (c n).D / Real.log 2 := by
      have hl2 := Real.log_pos one_lt_two
      rw [le_div_iff₀ hl2, ← Real.log_pow]
      by_cases hz : lastLevel (c n).P.B u = 0
      · rw [hz, pow_zero, Real.log_one]; exact Real.log_nonneg (by linarith)
      apply Real.log_le_log (by positivity)
      unfold lastLevel at hz ⊢
      have h3 : ⌊u / (c n).P.B⌋₊ ≠ 0 := by intro h; rw [h] at hz; simp at hz
      have h4 : ((2 ^ Nat.log 2 ⌊u / (c n).P.B⌋₊ : ℕ) : ℝ) ≤ ⌊u / (c n).P.B⌋₊ := by exact_mod_cast Nat.pow_log_le_self 2 h3
      push_cast at h4
      refine h4.trans ((Nat.floor_le (by positivity)).trans (le_trans ?_ hu2))
      by_cases hB : (c n).P.B = 0
      · rw [hB]; simp; exact hu0.le
      · exact div_le_self hu0.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hB)
    have : (S.card : ℝ) ≤ lastLevel (c n).P.B u + 1 := by exact_mod_cast h1
    linarith
  have c3 : (S.card : ℝ) * (c n).D ^ (2 + X.P₀.σ) ≤ (c n).D ^ (2 + 2 * X.P₀.σ) := by
    calc _ ≤ (c n).D ^ X.P₀.σ * (c n).D ^ (2 + X.P₀.σ) := by gcongr
      _ = _ := by rw [← Real.rpow_add h0]; congr 1; ring
  have ht' := Real.rpow_nonneg ht.le (1 - X.P₀.σ)
  have hDp := Real.rpow_nonneg h0.le (2 + 2 * X.P₀.σ)
  calc _ ≤ k2 ^ 3 * Cm / (c n).T * (t ^ (1 - X.P₀.σ) / (1 - q) * Ah + (c n).D ^ (2 + 2 * X.P₀.σ)) := by gcongr
    _ ≤ k2 ^ 3 * Cm / (c n).T * ((1 / (1 - q) + 1) * (t ^ (1 - X.P₀.σ) * Ah + (c n).D ^ (2 + 2 * X.P₀.σ))) := by
      gcongr
      have a1 : 0 ≤ t ^ (1 - X.P₀.σ) * Ah := mul_nonneg ht' hAh
      have a2 : 0 ≤ 1 / (1 - q) * (c n).D ^ (2 + 2 * X.P₀.σ) := by positivity
      have a3 : t ^ (1 - X.P₀.σ) / (1 - q) * Ah = 1 / (1 - q) * (t ^ (1 - X.P₀.σ) * Ah) := by ring
      rw [a3]; linarith
    _ = _ := by ring
/-- F.19 from F.12, the first claim of F.17, and the lemmas of Part B -/
theorem F_19_all (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (h12 : F_12v rk X) (h17 : F_17av rk X) : F_19v rk X ∧ F_19fix rk X := by
  have h := F_19_cite hX hm h8 (F_17c_cite hX hm h8 hwf h17 (F_17b_cite hX hm h8 h12)) (F_18_cite hX h8)
  exact ⟨h, F_19fix_of_seq h⟩

end FH.U
#print axioms FH.U.EC_le_of_at
#print axioms FH.U.EC_sum
#print axioms FH.U.gg_nn
#print axioms FH.U.F_17b_cite
#print axioms FH.U.F_19_all
