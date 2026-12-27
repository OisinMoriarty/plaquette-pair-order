/-
FH.FR_Cite2: (F28) of F.17 (l. 3816) from F.12 (l. 3736). Named hypothesis: `MeasOk rk`. No axioms, no `sorry`.
-/
import FH.FR_Cite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-- the candidate with side fixed to `u` -/
def Cnd.at (r : Cnd) (u : ℝ) : RCand := ⟨r.x, u, r.law, r.κ⟩
theorem Cnd.Ok.at {P : Params} {D c₀ κ₀ : ℝ} {Q : Box} {r : Cnd} (h : r.Ok P D c₀ κ₀ Q) {u : ℝ} (hu : u ∈ r.sides) : (r.at u).Ok P D c₀ κ₀ Q := by
  refine ⟨h.1.trans ?_, h.2.1 u hu, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 u hu⟩
  show r.r ≤ u
  unfold Cnd.sides at hu; split at hu
  · exact hu.1
  · exact (show u = r.r from hu).ge
theorem Cnd.sides_meas (r : Cnd) : MeasurableSet r.sides := by unfold Cnd.sides; split <;> measurability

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

/-! ## The sum over the levels -/
theorem geo_tail {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (N : ℕ) (p : ℕ → Prop) [DecidablePred p] (h : ∀ j, p j → q ^ j ≤ t) (ht : 0 ≤ t) :
    ∑ j ∈ (Finset.range N).filter p, q ^ j ≤ t / (1 - q) := by
  by_cases hS : ((Finset.range N).filter p).Nonempty
  · set j0 := ((Finset.range N).filter p).min' hS
    have hj0 := ((Finset.range N).filter p).min'_mem hS
    have hsub : (Finset.range N).filter p ⊆ Finset.Ico j0 N := fun j hj =>
      Finset.mem_Ico.2 ⟨Finset.min'_le _ _ hj, Finset.mem_range.1 (Finset.mem_filter.1 hj).1⟩
    calc _ ≤ ∑ j ∈ Finset.Ico j0 N, q ^ j := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = q ^ j0 * ∑ i ∈ Finset.range (N - j0), q ^ i := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pow_add _ _ _
      _ ≤ t * (1 - q)⁻¹ := by
        gcongr
        · exact h _ (Finset.mem_filter.1 hj0).2
        · rw [← tsum_geometric_of_lt_one hq.le hq1]
          exact (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _ fun _ _ => by positivity
      _ = _ := by rw [div_eq_mul_inv]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.sum_empty]; exact div_nonneg ht (by linarith)

theorem JM.sum {S : Finset ℕ} {φ : ℕ → MHist → Box → ℝ≥0∞} (h : ∀ j, JM (φ j)) : JM fun h Q' => ∑ j ∈ S, φ j h Q' :=
  fun Q lam G k ev ph x => Finset.measurable_sum _ fun j _ => h j Q lam G k ev ph x
theorem JM.cmul {φ : MHist → Box → ℝ≥0∞} (a : ℝ≥0∞) (h : JM φ) : JM fun h Q' => a * φ h Q' :=
  fun Q lam G k ev ph x => (h Q lam G k ev ph x).const_mul a
/-- fixed side as a `Cnd` -/
def RCand.cnd (r : RCand) : Cnd := ⟨r.x, r.u, false, r.law, r.κ⟩
theorem RCand.EC_cnd (c : Case) (w : Wit) (r : RCand) (φ : MHist → Box → ℝ≥0∞) : w.EC rk c r.cnd φ = w.EE rk c r φ := by
  unfold Wit.EC Wit.EE Cnd.avg RCand.avg RCand.cnd; rfl
theorem EC_cmul (c : Case) (w : Wit) (r : Cnd) {a : ℝ≥0∞} (ha : a ≠ ⊤) (φ : MHist → Box → ℝ≥0∞) :
    w.EC rk c r (fun h Q' => a * φ h Q') = a * w.EC rk c r φ := by
  have h1 : ∀ fl, r.avg (fun Q' => a * φ (w.h fl) Q') = a * r.avg fun Q' => φ (w.h fl) Q' := by
    intro fl
    have hp : ∀ κ u (F : V3 → ℝ≥0∞), placeE κ u (fun v => a * F v) = a * placeE κ u F := by
      intro κ u F; unfold placeE; rw [lintegral_const_mul' _ _ ha]; ring
    unfold Cnd.avg
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ph => ?_
    rw [mul_left_comm]; congr 1
    split
    · simp only [hp]; rw [lintegral_const_mul' _ _ ha]; ring
    · exact hp _ _ _
  unfold Wit.EC Wit.E
  simp only [h1]
  rw [← mul_div_assoc]; congr 1
  unfold Wit.mass Zw ZG kernelF
  rw [mul_left_comm a, mul_left_comm a]; congr 2
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ha]; exact lintegral_congr fun ts => by ring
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

/-- `u^3 a(u)^2 ≥ T(D)/(2K²)^3` for `D/(2K²) ≤ u ≤ D` -/
theorem Tu_ge {P : Params} (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) {u D k : ℝ} (hk : 0 < k) (h0 : 0 < D) (h1 : D / k ≤ u) (h2 : u ≤ D) (H : ℝ≥0∞) :
    TT P H D / k ^ 3 ≤ TT P H u := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) h1
  have a1 := amp_anti hγ hθ hu h2 H
  have a0 := amp_pos P H h0
  unfold TT
  calc _ = amp P H D ^ 2 * (D / k) ^ 3 := by rw [div_pow]; ring
    _ ≤ _ := by gcongr

theorem er_mul {x y : ℝ} (hx : 0 ≤ x) : er (x * y) = er x * er y := ENNReal.ofReal_mul hx
theorem hfun_abs (x : ℝ) : hfun |x| = hfun x := by unfold hfun; rw [sq_abs, abs_abs]
theorem hfun_nonneg (x : ℝ) : 0 ≤ hfun x := le_min (sq_nonneg _) (abs_nonneg _)

open Classical in
/-- the trace sum by levels -/
theorem trace_levels (c : Case) (t : ℝ) (h : MHist) (Q' : Box) (hs : 0 < Q'.s) (hT : 0 < TT c.P c.H Q'.s) : er (trace rk c t h Q') =
    ∑ j ∈ (Finset.range (lastLevel c.P.B Q'.s + 1)).filter (fun j => (1 / 2 : ℝ) ^ j ≤ t), er (((2 : ℝ) ^ j) ^ c.P.σ / TT c.P c.H Q'.s) *
      er (∑ T ∈ tilesAt j, (Q'.s / 2 ^ j) ^ 3 * hfun (|Fc rk c.P h Q' T| / (Q'.s / 2 ^ j) ^ 2)) := by
  have hnn : ∀ j, 0 ≤ ∑ T ∈ tilesAt j, (Q'.s / 2 ^ j) ^ 3 * hfun (|Fc rk c.P h Q' T| / (Q'.s / 2 ^ j) ^ 2) := fun j =>
    Finset.sum_nonneg fun T _ => mul_nonneg (by positivity) (hfun_nonneg _)
  simp_rw [← ENNReal.ofReal_mul (show ∀ {j : ℕ}, 0 ≤ ((2 : ℝ) ^ j) ^ c.P.σ / TT c.P c.H Q'.s from fun {j} => by positivity)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (hnn j)]
  congr 1
  unfold trace
  rw [Finset.sum_filter, sum_allTiles, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : ∀ T ∈ tilesAt j, T.width Q' = Q'.s / 2 ^ j := by
    intro T hT; unfold Tile.width; rw [(mem_tilesAt.1 hT).1]
  have hle : (Q'.s / 2 ^ j ≤ t * Q'.s) ↔ (1 / 2 : ℝ) ^ j ≤ t := by
    rw [div_eq_mul_inv, mul_comm Q'.s, mul_le_mul_iff_left₀ hs, one_div, inv_pow]
  rw [Finset.sum_congr rfl fun T hT => by rw [hw T hT]]
  by_cases hj : (1 / 2 : ℝ) ^ j ≤ t
  · simp only [if_pos hj, if_pos (hle.2 hj)]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    have : Q'.s / (Q'.s / 2 ^ j) = 2 ^ j := by field_simp
    rw [this, ← hfun_abs (Fc rk c.P h Q' T / _), abs_div, abs_of_nonneg (by positivity : 0 ≤ (Q'.s / 2 ^ j) ^ 2)]; ring
  · simp only [if_neg hj, if_neg (fun h => hj (hle.1 h)), Finset.sum_const_zero, zero_div]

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

#print axioms F_17b_cite
#print axioms F_19_all
#print axioms EC_le_of_at
#print axioms trace_levels
end FH
