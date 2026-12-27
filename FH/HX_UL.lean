/-
FH.HX_UL: the Jensen step of Lemma G.13, part 1: integrals over the histories of the torus with a general exponent; Hoelder in the exponent, upper and lower bounds; two lemmas on real functions
with bounded second differences. No axioms, no `sorry`.
-/
import FH.P_Hold
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH FH.P
local notation "er" => ENNReal.ofReal

/-! ## real functions -/
/-- a bounded midpoint-convex function on `[0,1]` that vanishes at the ends is `≤ 0` -/
lemma mid_nonpos {D : ℝ → ℝ} {B : ℝ} (hB : ∀ x, 0 ≤ x → x ≤ 1 → D x ≤ B) (h0 : D 0 = 0) (h1 : D 1 = 0)
    (hm : ∀ x h, 0 ≤ x - h → x - h ≤ 1 → 0 ≤ x + h → x + h ≤ 1 → 2 * D x ≤ D (x + h) + D (x - h)) : ∀ x, 0 ≤ x → x ≤ 1 → D x ≤ 0 := by
  have step : ∀ B : ℝ, (∀ x, 0 ≤ x → x ≤ 1 → D x ≤ B) → ∀ x, 0 ≤ x → x ≤ 1 → D x ≤ B / 2 := fun B hB x x0 x1 => by
    rcases le_total x (1 / 2) with h | h
    · have := hm x x (by linarith) (by linarith) (by linarith) (by linarith)
      rw [sub_self, h0] at this; have := hB (x + x) (by linarith) (by linarith); linarith
    · have := hm x (1 - x) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show x + (1 - x) = 1 by ring, h1] at this; have := hB (x - (1 - x)) (by linarith) (by linarith); linarith
  have all : ∀ k : ℕ, ∀ x, 0 ≤ x → x ≤ 1 → D x ≤ B * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simpa using hB
    | succ k ih => intro x x0 x1; refine (step _ ih x x0 x1).trans_eq (by rw [pow_succ]; ring)
  intro x x0 x1
  have t : Tendsto (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) atTop (𝓝 (B * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul B
  rw [mul_zero] at t
  exact ge_of_tendsto' t fun k => all k x x0 x1
/-- second differences bounded below: interpolation between `0` and `t` -/
lemma interp {f : ℝ → ℝ} {c B t : ℝ} (hB : ∀ x, |x| ≤ |t| → |f x| ≤ B) (hm : ∀ x h, |x + h| ≤ |t| → |x - h| ≤ |t| → 2 * f x ≤ f (x + h) + f (x - h) + 2 * c * h ^ 2) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    f (l * t) ≤ (1 - l) * f 0 + l * f t + c * l * (1 - l) * t ^ 2 := by
  have ab : ∀ x, 0 ≤ x → x ≤ 1 → |x * t| ≤ |t| := fun x x0 x1 => by rw [abs_mul, abs_of_nonneg x0]; exact mul_le_of_le_one_left (abs_nonneg _) x1
  have := mid_nonpos (D := fun x => f (x * t) + c * x ^ 2 * t ^ 2 - ((1 - x) * f 0 + x * (f t + c * t ^ 2))) (B := B + |c| * t ^ 2 + (B + (B + |c| * t ^ 2))) (fun x x0 x1 => ?_) (by simp) (by simp) (fun x h a1 a2 a3 a4 => ?_) l l0 l1
  · dsimp only at this; nlinarith
  · have b1 := abs_le.mp (hB _ (ab x x0 x1)); have b2 := abs_le.mp (hB 0 (by simp)); have b3 := abs_le.mp (hB t le_rfl)
    have c1 := abs_le.mp (le_refl |c|); have t2 := sq_nonneg t
    have x2 : x ^ 2 ≤ 1 := by nlinarith
    have d1 : c * x ^ 2 * t ^ 2 ≤ |c| * t ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ t2
      nlinarith [abs_nonneg c, sq_nonneg x]
    have d2 : -((1 - x) * f 0) ≤ B := by nlinarith
    have d3 : -(x * (f t + c * t ^ 2)) ≤ B + |c| * t ^ 2 := by
      have : -(f t + c * t ^ 2) ≤ B + |c| * t ^ 2 := by nlinarith
      have p : 0 ≤ B + |c| * t ^ 2 := by have := abs_nonneg c; have := mul_nonneg this t2; linarith
      nlinarith
    dsimp only; linarith
  · have := hm (x * t) (h * t) (by rw [← add_mul]; exact ab _ a3 a4) (by rw [← sub_mul]; exact ab _ a1 a2)
    rw [← add_mul, ← sub_mul] at this
    dsimp only; nlinarith
/-- three one-sided estimates give differentiability at `0` -/
lemma diff0 {u : ℝ → ℝ} {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (h1 : ∀ t l, |t| ≤ r → 0 < l → l < 1 → u (l * t) ≤ (1 - l) * u 0 + l * u t + l * K * t ^ 2)
    (h2 : ∀ t, |t| ≤ r → u t + u (-t) ≤ 2 * u 0 + K * t ^ 2) (h3 : ∀ t, |t| ≤ r → 2 * u 0 ≤ u t + u (-t) + K * t ^ 2) : ∃ D, HasDerivAt u D 0 := by
  let q : ℝ → ℝ := fun t => (u t - u 0) / t
  have eq : ∀ t, t ≠ 0 → u t = u 0 + q t * t := fun t ht => by simp only [q]; field_simp; ring
  -- monotonicity on both sides
  have m1 : ∀ s t, 0 < s → s < t → t ≤ r → q s ≤ q t + K * t := fun s t s0 st tr => by
    have t0 : 0 < t := s0.trans st
    have := h1 t (s / t) (by rwa [abs_of_pos t0]) (div_pos s0 t0) ((div_lt_one t0).2 st)
    rw [div_mul_cancel₀ _ t0.ne', eq s s0.ne', eq t t0.ne'] at this
    have e : (1 - s / t) * u 0 + s / t * (u 0 + q t * t) + s / t * K * t ^ 2 = u 0 + (q t + K * t) * s := by field_simp; ring
    rw [e] at this; exact le_of_mul_le_mul_right (by linarith) s0
  have m2 : ∀ s t, 0 < s → s < t → t ≤ r → q (-t) - K * t ≤ q (-s) := fun s t s0 st tr => by
    have t0 : 0 < t := s0.trans st
    have := h1 (-t) (s / t) (by rwa [abs_neg, abs_of_pos t0]) (div_pos s0 t0) ((div_lt_one t0).2 st)
    rw [show s / t * -t = -s by field_simp, eq (-s) (by linarith), eq (-t) (by linarith)] at this
    have e : (1 - s / t) * u 0 + s / t * (u 0 + q (-t) * -t) + s / t * K * (-t) ^ 2 = u 0 - (q (-t) - K * t) * s := by field_simp; ring
    rw [e] at this; exact le_of_mul_le_mul_right (by linarith) s0
  have m3 : ∀ t, 0 < t → t ≤ r → q t ≤ q (-t) + K * t := fun t t0 tr => by
    have := h2 t (by rwa [abs_of_pos t0]); rw [eq t t0.ne', eq (-t) (by linarith)] at this
    exact le_of_mul_le_mul_right (by nlinarith) t0
  have m4 : ∀ t, 0 < t → t ≤ r → q (-t) ≤ q t + K * t := fun t t0 tr => by
    have := h3 t (by rwa [abs_of_pos t0]); rw [eq t t0.ne', eq (-t) (by linarith)] at this
    exact le_of_mul_le_mul_right (by nlinarith) t0
  let S := (fun t => q t + K * t) '' Set.Ioc 0 r
  have bb : BddBelow S := ⟨q (-r) - 2 * K * r, by
    rintro _ ⟨t, ⟨t0, tr⟩, rfl⟩
    have a := m4 t t0 tr
    have Kt : K * t ≤ K * r := mul_le_mul_of_nonneg_left tr hK
    have K0 : 0 ≤ K * t := mul_nonneg hK t0.le
    rcases tr.eq_or_lt with h | h
    · subst h; dsimp only; linarith
    · have := m2 t r t0 h le_rfl; dsimp only; linarith⟩
  have ne : S.Nonempty := ⟨_, r, ⟨hr, le_rfl⟩, rfl⟩
  refine ⟨sInf S, ?_⟩
  set D := sInf S with hD
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η η0
  obtain ⟨_, ⟨t0, ⟨p0, p1⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ne (show sInf S < D + η / 2 by linarith)
  dsimp only at hlt
  have lo : ∀ t, 0 < t → t ≤ r → D ≤ q t + K * t := fun t a b => csInf_le bb ⟨t, ⟨a, b⟩, rfl⟩
  have Kp : 0 < K + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < min t0 (η / 2 / (K + 1)) from lt_min p0 (by positivity))] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hx
  obtain ⟨x1, x2⟩ := hx
  rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases eq_or_ne x 0 with rfl | xn
  · simp
  have xp := abs_pos.mpr xn
  have Kx : K * |x| ≤ η / 2 := by
    have := (lt_div_iff₀ Kp).mp x2; nlinarith
  have up := m1 |x| t0 xp x1 p1
  have lw := lo |x| xp (x1.le.trans p1)
  have key : |q x - D| ≤ η := by
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at up lw Kx; rw [abs_le]; constructor <;> linarith
    · have xr : -x ≤ r := by rw [← e]; exact x1.le.trans p1
      have x0 : 0 < -x := by rw [← e]; exact xp
      have a := m3 (-x) x0 xr; have b := m4 (-x) x0 xr
      rw [neg_neg] at a b
      rw [e] at up lw Kx; rw [abs_le]; constructor
      · nlinarith [m1 (-x) t0 x0 (by rw [← e]; exact x1) p1]
      · -- `q x ≤ q (-x) + K|x|`, `q(-x) ≤ D + η/2`
        linarith
  rw [eq x xn, show u 0 + q x * x - u 0 - x * D = (q x - D) * x by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right key (abs_nonneg _)
lemma exp_two (x : ℝ) : Real.exp x - 1 - x ≤ x ^ 2 * Real.exp |x| := by
  have e1 := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with h | h
  · have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2; nlinarith [sq_nonneg x]
  · have x2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e]; nlinarith [Real.exp_pos x]
    · have := Real.exp_le_one_iff.mpr h0.le; rw [e] at h e1 ⊢; nlinarith
lemma log_lo {v : ℝ} (h : |v| ≤ 1 / 2) : v - 2 * v ^ 2 ≤ Real.log (1 + v) := by
  obtain ⟨a, b⟩ := abs_le.mp h
  have p : 0 < 1 + v := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos p)
  rw [show 1 - (1 + v)⁻¹ = v / (1 + v) by field_simp; ring, le_div_iff₀ p]
  nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1 + 2 * v by linarith)]
lemma log_hi {v : ℝ} (h : |v| ≤ 1 / 2) : Real.log (1 + v) ≤ v := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + v by linarith [(abs_le.mp h).1]); linarith

/-! ## integrals with an exponent -/
abbrev W0 (d : ℕ) := Fin d × Fin d → Letter
abbrev Expo (d : ℕ) := (w : W0 d) → (n : ℕ) → (Fin n → FreeEvent) → (Fin n → ℝ) → ℝ
section jj
variable (P : Params) (g : ℝ) (d J : ℕ)
def okw (w : W0 d) {n : ℕ} (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) : Prop :=
  (∀ i, FHG.okT d (ev i)) ∧ ∃ v, run (TH d J (FHG.perW w) ts ev).acts (FHG.perW w) = some v ∧ ∀ x ∈ (FHG.tbox d 1).sites, v x = FHG.perW w x
open Classical in
def wt (e : Expo d) (w : W0 d) (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) : ℝ≥0∞ := if okw d J w ev ts then er ((∏ i, amplitude P g (ev i)) * Real.exp (e w n ev ts)) else 0
def JJ (e : Expo d) : ℝ≥0∞ := ∑' w : W0 d, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, wt P g d J e w n ev ts
def LL (e : Expo d) : ℝ := Real.log (JJ P g d J e).toReal
/-- measurable, bounded by `B + a n` -/
structure Nice (e : Expo d) (B a : ℝ) : Prop where
  meas : ∀ w n ev, Measurable (e w n ev)
  bd : ∀ w n ev ts, |e w n ev ts| ≤ B + a * n
variable {P g d J}
lemma wt_meas {e : Expo d} {B a : ℝ} (h : Nice d e B a) (w n ev) : Measurable (wt P g d J e w n ev) := by
  classical
  unfold wt
  refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (h.meas w n ev)).const_mul _)) measurable_const
  exact (MeasurableSet.const (∀ i, FHG.okT d (ev i))).inter (measurableSet_setOf.mpr ((acts_tame d J (FHG.perW w) ev).run (FHG.perW w) fun o => ∃ v, o = some v ∧ ∀ x ∈ (FHG.tbox d 1).sites, v x = FHG.perW w x))
lemma JJ_shift (e : Expo d) (k : ℝ) : JJ P g d J (fun w n ev ts => e w n ev ts + k) = er (Real.exp k) * JJ P g d J e := by
  unfold JJ
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun w => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun ts => ?_
  unfold wt; split_ifs
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]; congr 1; ring
  · simp
lemma JJ_hol {e f h : Expo d} {B a B' a' α β k : ℝ} (hf : Nice d f B a) (hh : Nice d h B' a') (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1)
    (H : ∀ w n ev ts, e w n ev ts ≤ α * f w n ev ts + β * h w n ev ts + k) : JJ P g d J e ≤ er (Real.exp k) * (JJ P g d J f ^ α * JJ P g d J h ^ β) := by
  have k1 : JJ P g d J (fun w n ev ts => e w n ev ts + -k) ≤ JJ P g d J f ^ α * JJ P g d J h ^ β := by
    unfold JJ
    refine hol_sum ha hb hab fun w => hol_sum ha hb hab fun n => hol_sum ha hb hab fun ev => hol_int ha hb hab _ (wt_meas hf w n ev) (wt_meas hh w n ev) fun ts => ?_
    unfold wt; split_ifs
    · rcases le_or_gt (∏ i, amplitude P g (ev i)) 0 with h0 | h0
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le)]; exact zero_le _
      · have := hol_pt ha hb hab (∏ i, amplitude P g (ev i)) 0 (f w n ev ts) (h w n ev ts) 0
        simp only [zero_add, add_zero] at this
        refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0.le)) this
        linarith [H w n ev ts]
    · exact zero_le _
  rw [JJ_shift] at k1
  calc JJ P g d J e = er (Real.exp k) * (er (Real.exp (-k)) * JJ P g d J e) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr
lemma card_let : Fintype.card Letter = 4 := by decide
lemma sites_c (hd : 0 < d) : (FHG.tbox d 1).sites.card = d * d := by
  unfold FHG.tbox Box.sites; rw [Finset.card_product, Int.card_Ico]; simp
lemma evs_c (hd : 0 < d) : ((evs d).card : ℝ) ≤ 528 * (d : ℝ) ^ 2 := by
  have : (evs d).card ≤ 528 * (d * d) := by
    unfold evs
    refine (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
    rw [Finset.card_product, Finset.card_product, sites_c hd]
    simp only [Finset.card_univ, Fintype.card_prod, card_let, Fintype.card_bool]; omega
  calc ((evs d).card : ℝ) ≤ ((528 * (d * d) : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring
lemma amp_le (g0 : 0 ≤ g) (g2 : g ≤ 2) (e : FreeEvent) : |amplitude P g e| ≤ 4 * |P.τ| := by
  have t := abs_nonneg P.τ
  cases e with
  | move x h a b a' b' => show |P.τ / 2| ≤ _; rw [abs_div, abs_two]; linarith
  | pin x a a' =>
    show |Real.sqrt 2 * g * P.τ| ≤ _
    have s2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) g0)]
    refine mul_le_mul_of_nonneg_right ?_ t
    nlinarith [Real.sqrt_nonneg 2]
lemma JJ_up {e : Expo d} {B a : ℝ} (hd : 0 < d) (hJ : 0 < J) (g0 : 0 ≤ g) (g2 : g ≤ 2) (h : Nice d e B a) :
    JJ P g d J e ≤ er (Real.exp (B + 2 * (d : ℝ) ^ 2 + 2112 * |P.τ| * Real.exp a * ((d : ℝ) ^ 2 * J))) := by
  classical
  set A : ℝ := 4 * |P.τ| * Real.exp a with hA
  have A0 : 0 ≤ A := by positivity
  set l := (FHG.tbox d J).len with hl
  have l0 : 0 < l := (FHG.tbox d J).hlen
  have lJ : l = J := by rw [hl]; unfold FHG.tbox Box.len; simp [hJ]
  have b1 : ∀ (w : W0 d) (n : ℕ) (ev : Fin n → FreeEvent), ∫⁻ ts in simplex (FHG.tbox d J) n, wt P g d J e w n ev ts ≤ er (Real.exp B * A ^ n) * er (l ^ n / n.factorial) := fun w n ev => by
    refine (lintegral_mono fun ts => (?_ : _ ≤ er (Real.exp B * A ^ n))).trans ?_
    · unfold wt; split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        have p1 : ∏ i, amplitude P g (ev i) ≤ (4 * |P.τ|) ^ n := by
          refine (le_abs_self _).trans ?_
          rw [Finset.abs_prod]
          exact (Finset.prod_le_prod (fun i _ => abs_nonneg _) (g := fun _ => 4 * |P.τ|) fun i _ => amp_le g0 g2 _).trans_eq (by rw [Finset.prod_const]; simp)
        have p2 : Real.exp (e w n ev ts) ≤ Real.exp B * Real.exp a ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h.bd w n ev ts)).2])
        refine (mul_le_mul p1 p2 (Real.exp_pos _).le (by positivity)).trans_eq ?_
        rw [hA, mul_pow]; ring
      · exact zero_le _
    · rw [setLIntegral_const]; exact mul_le_mul_left' (FH.DR.simplex_vol _ n) _
  have b2 : ∀ (w : W0 d) (n : ℕ), ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, wt P g d J e w n ev ts ≤ er (Real.exp B * (((evs d).card * A * l) ^ n / n.factorial)) := fun w n => by
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => evs d) fun ev hev => ?_]
    · refine (Finset.sum_le_sum fun ev _ => b1 w n ev).trans ?_
      rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; rw [mul_pow, mul_pow]; ring
    · have : ¬ ∀ i, FHG.okT d (ev i) := fun h => hev (Fintype.mem_piFinset.mpr fun i => evs_mem d (h i))
      refine (lintegral_congr fun ts => ?_).trans lintegral_zero
      unfold wt; rw [if_neg fun h => this h.1]
  have b3 : ∀ w : W0 d, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, wt P g d J e w n ev ts ≤ er (Real.exp B * Real.exp ((evs d).card * A * l)) := fun w => by
    refine (ENNReal.tsum_le_tsum (b2 w)).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((Real.summable_pow_div_factorial _).mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold JJ
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun w _ => b3 w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, card_let, Fintype.card_prod, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have four : ((4 ^ (d * d) : ℕ) : ℝ) ≤ Real.exp (2 * (d : ℝ) ^ 2) := by
    have e2 : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ); rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    calc ((4 ^ (d * d) : ℕ) : ℝ) = 4 ^ (d * d) := by push_cast; rfl
      _ ≤ Real.exp 2 ^ (d * d) := pow_le_pow_left₀ (by norm_num) e2 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ee : ((evs d).card : ℝ) * A * l ≤ 2112 * |P.τ| * Real.exp a * ((d : ℝ) ^ 2 * J) := by
    rw [lJ]
    calc ((evs d).card : ℝ) * A * J ≤ 528 * (d : ℝ) ^ 2 * A * J := by gcongr; exact evs_c hd
      _ = _ := by rw [hA]; ring
  calc ((4 ^ (d * d) : ℕ) : ℝ) * (Real.exp B * Real.exp ((evs d).card * A * l)) ≤ Real.exp (2 * (d : ℝ) ^ 2) * (Real.exp B * Real.exp (2112 * |P.τ| * Real.exp a * ((d : ℝ) ^ 2 * J))) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
lemma JJ_lo {e : Expo d} {B a : ℝ} (h : Nice d e B a) : er (Real.exp (-B)) ≤ JJ P g d J e := by
  classical
  let w0 : W0 d := fun _ => Letter.e
  refine le_trans ?_ (ENNReal.le_tsum w0)
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have v : volume (simplex (FHG.tbox d J) 0) = 1 := by
    have : simplex (FHG.tbox d J) 0 = Set.univ := Set.eq_univ_of_forall fun ts => ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [this, volume_pi, Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have k : ∀ ts : Fin 0 → ℝ, er (Real.exp (-B)) ≤ wt P g d J e w0 0 Fin.elim0 ts := fun ts => by
    have ac : (TH d J (FHG.perW w0) ts (Fin.elim0 : Fin 0 → FreeEvent)).acts = [] := by unfold FHG.THist.acts FHG.THist.nodes TH; simp [chron, FHG.Graph.empty]
    unfold wt; rw [if_pos ⟨fun i => i.elim0, FHG.perW w0, by rw [ac]; rfl, fun x _ => rfl⟩, Fin.prod_univ_zero, one_mul]
    have := (abs_le.mp (h.bd w0 0 Fin.elim0 ts)).1
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_); push_cast at this; linarith
  calc er (Real.exp (-B)) = ∫⁻ ts in simplex (FHG.tbox d J) 0, er (Real.exp (-B)) := by rw [setLIntegral_const, v, mul_one]
    _ ≤ _ := lintegral_mono k
lemma JJ_add {e f h k : Expo d} {B a B' a' c1 c2 : ℝ} (he : Nice d e B a) (hh : Nice d h B' a') (p1 : 0 ≤ c1) (p2 : 0 ≤ c2) (H : ∀ w n ev ts, Real.exp (e w n ev ts) + Real.exp (f w n ev ts) ≤ c1 * Real.exp (h w n ev ts) + c2 * Real.exp (k w n ev ts))
    (A0 : ∀ e, 0 ≤ amplitude P g e) : JJ P g d J e + JJ P g d J f ≤ er c1 * JJ P g d J h + er c2 * JJ P g d J k := by
  unfold JJ
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]; refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]; refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]; refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (wt_meas he w n ev), ← lintegral_add_left ((wt_meas hh w n ev).const_mul _)]
  refine lintegral_mono fun ts => ?_
  unfold wt; split_ifs
  · have q0 : 0 ≤ ∏ i, amplitude P g (ev i) := Finset.prod_nonneg fun i _ => A0 _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (H w n ev ts) q0
    linarith
  · simp
/-! ## logarithms -/
section lg
variable (hd : 0 < d) (hJ : 0 < J) (g0 : 0 ≤ g) (g2 : g ≤ 2)
include hd hJ g0 g2
lemma JJ_ne {e : Expo d} {B a : ℝ} (h : Nice d e B a) : JJ P g d J e ≠ ⊤ ∧ 0 < (JJ P g d J e).toReal := by
  have t := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (JJ_up (P := P) hd hJ g0 g2 h)
  exact ⟨t, ENNReal.toReal_pos (ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (JJ_lo h))) t⟩
lemma LL_up {e : Expo d} {B a : ℝ} (h : Nice d e B a) : LL P g d J e ≤ B + 2 * (d : ℝ) ^ 2 + 2112 * |P.τ| * Real.exp a * ((d : ℝ) ^ 2 * J) := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (JJ_up (P := P) hd hJ g0 g2 h)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  exact (Real.log_le_iff_le_exp (JJ_ne hd hJ g0 g2 h).2).mpr this
lemma LL_lo {e : Expo d} {B a : ℝ} (h : Nice d e B a) : -B ≤ LL P g d J e := by
  have := ENNReal.toReal_mono (JJ_ne hd hJ g0 g2 h).1 (JJ_lo (P := P) (g := g) (J := J) h)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  exact (Real.le_log_iff_exp_le (JJ_ne hd hJ g0 g2 h).2).mpr this
lemma LL_hol {e f h : Expo d} {B a B' a' B'' a'' α β k : ℝ} (he : Nice d e B'' a'') (hf : Nice d f B a) (hh : Nice d h B' a') (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1)
    (H : ∀ w n ev ts, e w n ev ts ≤ α * f w n ev ts + β * h w n ev ts + k) : LL P g d J e ≤ α * LL P g d J f + β * LL P g d J h + k := by
  obtain ⟨f1, f2⟩ := JJ_ne (P := P) hd hJ g0 g2 hf
  obtain ⟨h1, h2⟩ := JJ_ne (P := P) hd hJ g0 g2 hh
  obtain ⟨e1, e2⟩ := JJ_ne (P := P) hd hJ g0 g2 he
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le f1) (ENNReal.rpow_ne_top_of_nonneg hb.le h1))) (JJ_hol (P := P) (g := g) (J := J) hf hh ha hb hab H)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at this
  have l := Real.log_le_log e2 this
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow f2, Real.log_rpow h2] at l
  unfold LL; linarith
end lg
end jj
end FH.HX.U
#print axioms FH.HX.U.diff0
#print axioms FH.HX.U.LL_hol
#print axioms FH.HX.U.JJ_add
