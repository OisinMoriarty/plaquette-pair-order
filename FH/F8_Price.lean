/-
The price window for F.4. Includes infinite prices, zero pin rate and
the slope test for the dyadic scale chosen in the version with pins.
-/
import FH.GR_17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH
local notation "er" => ENNReal.ofReal
open FHG (Fix3)
variable {F : Fix3} {w s R : ℝ} {H Ha : ℝ≥0∞} {b : Fin 3 → ℝ}

structure Price (F : Fix3) (w : ℝ) (H Ha : ℝ≥0∞) : Prop where
  high : er (FHG.cstar F.X.P₀ * w ^ F.ξ) ≤ H
  window : FHG.B9 F.X.P₀ w H Ha

theorem cs_pos (F : Fix3) : 0 < FHG.cstar F.X.P₀ := by unfold FHG.cstar; positivity
theorem del (h : F.Ok) : 0 < F.X.P₀.δ := by unfold Params.δ; linarith [h.x.g11.1]
theorem Price.down (p : Price F w H Ha) (h : F.Ok) (hs : 0 < s) (l : s ≤ w) : Price F s H Ha := by
  have hx := (FHGR.exps h).2.2.1
  exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le l hx.le)
    (cs_pos F).le)).trans p.high, FHGR.B9.anti (del h).le hs l p.window⟩
theorem tilt_down (h : F.Ok) (hs : 0 < s) (l : s ≤ w) (t : FHG.B10 F.X.P₀ w H b) :
    FHG.B10 F.X.P₀ s H b := by
  have a := h.x.g11
  exact FHGR.B10.anti h.gpos.le (by linarith [a.1, a.2.2.2.2.1]) (del h).le hs l t

theorem tilt_unit (h : F.Ok) (hw : 1 ≤ w) (t : FHG.B10 F.X.P₀ w H b) :
    FHG.n3 b ≤ 1 :=
  (t.trans (min_le_left _ _)).trans (Real.rpow_le_one_of_one_le_of_nonpos hw (neg_nonpos.mpr h.gpos.le))

theorem tilt_test (h : F.Ok) (hs : 1 ≤ s)
    (l : FHG.n3 b ≤ s ^ (-(F.X.P₀.γ + F.X.P₀.δ))) (H : ℝ≥0∞) :
    FHG.B10 F.X.P₀ s H b := by
  have d := del h
  refine le_min (l.trans (Real.rpow_le_rpow_of_exponent_le hs (by linarith))) (l.trans ?_)
  rw [show -(F.X.P₀.γ + F.X.P₀.δ) = -F.X.P₀.δ + -F.X.P₀.γ by ring, Real.rpow_add (by linarith : 0 < s)]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

theorem price_pins (h : F.Ok) {z : ℝ} (z0 : 0 ≤ z) (hz : z ≤ Real.exp (-(R^F.X.κ₁))) (hr : 1 ≤ R) :
    ∃ H, Price F R H H ∧ gOf H = z := by
  have u : ∀ a : ℝ≥0∞, FHG.B9 F.X.P₀ R a a := fun a => by
    have b : er (1 - R^(-F.X.P₀.δ)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))
    exact ⟨(mul_le_mul' b (le_refl a)).trans_eq (one_mul a),le_rfl⟩
  rcases z0.eq_or_lt with rfl|z0
  · exact ⟨⊤,⟨le_top,u _⟩,by simp [gOf]⟩
  have hlog : R^F.X.κ₁ ≤ -Real.log z := by
    have t := Real.log_le_log z0 hz
    rw [Real.log_exp] at t
    linarith
  have xi := (FHGR.exps h).2.2.1
  have cs : FHG.cstar F.X.P₀ ≤ 1 := by
    unfold FHG.cstar
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (F.X.P₀.K:ℝ)]) (neg_nonpos.mpr xi.le)
  have u1 := (mul_le_of_le_one_left (by positivity : 0 ≤ R^F.ξ) cs).trans
    ((Real.rpow_le_rpow_of_exponent_le hr h.x.g5.1.le).trans hlog)
  refine ⟨er (-Real.log z),⟨ENNReal.ofReal_le_ofReal u1,u _⟩,?_⟩
  rw [gOf,if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ((by positivity : 0 ≤ R^F.X.κ₁).trans hlog),neg_neg,Real.exp_log z0]

theorem price_length (h : F.Ok) : ∃ K : ℝ, 1 ≤ K ∧ ∀ w : ℝ, 1 ≤ w → ∀ H Ha, Price F w H Ha → w * gOf Ha ≤ K := by
  have hx := (FHGR.exps h).2.2.1
  have hc := cs_pos F
  have l := (isLittleO_log_rpow_atTop hx).bound (show 0 < FHG.cstar F.X.P₀/2 by positivity)
  have d := (tendsto_rpow_neg_atTop (del h)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨w0,hw0⟩ := eventually_atTop.1 (l.and d)
  refine ⟨max w0 1, le_max_right _ _, fun w hw H Ha p => ?_⟩
  by_cases a : w0 ≤ w
  swap
  · exact (mul_le_of_le_one_right (by linarith : 0 ≤ w) (FHGR.gOf_mem Ha).2).trans
      ((le_of_not_ge a).trans (le_max_left _ _))
  have p0 : 0 < w := by linarith
  obtain ⟨u,v⟩ := hw0 w a
  rw [Real.norm_of_nonneg (Real.log_nonneg hw), Real.norm_of_nonneg (by positivity)] at u
  have y : er (Real.log w) ≤ Ha := by
    refine le_trans ?_ ((mul_le_mul' le_rfl p.high).trans p.window.1)
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1-w^(-F.X.P₀.δ))]
    refine ENNReal.ofReal_le_ofReal (u.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right v.le (show 0 ≤ FHG.cstar F.X.P₀ * w^F.ξ by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  unfold gOf
  split_ifs with ha
  · simp
  have x := ENNReal.toReal_mono ha y
  rw [ENNReal.toReal_ofReal (Real.log_nonneg hw)] at x
  calc
    _ ≤ w * Real.exp (-Real.log w) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg x)) p0.le
    _ = 1 := by rw [Real.exp_neg,Real.exp_log p0,mul_inv_cancel₀ p0.ne']
end FH.F8
#print axioms FH.F8.price_length
#print axioms FH.F8.price_pins
