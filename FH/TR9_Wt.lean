/-
FH.TR9_Wt: the density of the field on the torus: ratio at two complex fields (`w_rat`), moments of the number of moves at a real field (`mom_up`), lower bound
for the total mass (`mass_low`). "Count moment at y" of Theorem C.12(d). No axioms, no `sorry`.
-/
import FH.HY_Mom
open MeasureTheory FH.C FH.PB FH.R6 FH.AR
open FH.PA hiding KT
open FH.PD hiding can_meas lint_val
open scoped ENNReal NNReal
open FHG (er)
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.PF hiding Cm
open FH.HY
local notation "KK" => FH.HY.KK
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- one action at two fields -/
theorem ta_rat (hor : Bool) {y y' : C.Fld} (hy : ‖y‖ ≤ 1 / 8) (hy' : ‖y'‖ ≤ 1 / 8) (a : Ac d) :
    ‖ta hor y' a‖ ≤ ‖ta hor y a‖ * Real.exp (5 * ‖y' - y‖ * if isMv a = true then 1 else 0) := by
  cases a with
  | inr p => simp only [ta, norm_one, one_mul]; exact Real.one_le_exp (by split_ifs <;> positivity)
  | inl e =>
    obtain ⟨e, he⟩ := e
    cases e with
    | pin x a a' =>
      have z : ta hor y' (Sum.inl ⟨.pin x a a', he⟩ : Ac d) = ta hor y (Sum.inl ⟨.pin x a a', he⟩ : Ac d) := by simp [ta, FHG.skw, dpl]
      rw [z]; exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by split_ifs <;> positivity))
    | move x h a b a' b' =>
      have mv : isMv (Sum.inl ⟨.move x h a b a' b', he⟩ : Ac d) = true := rfl
      rw [if_pos mv, mul_one]
      have ok : ordMove a b a' b' = true := (evo_mem.1 he).2
      have hs := FHG.skw_le hor x h a b a' b' ok
      have hd : |dpl true (.move x h a b a' b')| + |dpl false (.move x h a b a' b')| ≤ 2 := by
        have key : |a.n - a'.n| ≤ 2 := by revert ok; cases a <;> cases b <;> cases a' <;> cases b' <;> decide
        have key' : |((a.n - a'.n : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast key
        unfold dpl; cases h <;> simpa using key'
      set s : ℝ := FHG.skw hor (.move x h a b a' b')
      set p : ℝ := dpl true (.move x h a b a' b')
      set q : ℝ := dpl false (.move x h a b a' b')
      set δ := ‖y' - y‖
      have dn : ∀ i, ‖y' i - y i‖ ≤ δ := fun i => norm_le_pi_norm (y' - y) i
      have δ0 : 0 ≤ δ := norm_nonneg _
      show ‖Complex.exp (y' 0 * p + y' 1 * q) * (1 + y' 3 * s)‖ ≤ ‖Complex.exp (y 0 * p + y 1 * q) * (1 + y 3 * s)‖ * _
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have e1 : (y' 0 * p + y' 1 * q).re ≤ (y 0 * p + y 1 * q).re + 2 * δ := by
        have : ((y' 0 - y 0) * p + (y' 1 - y 1) * q).re ≤ 2 * δ := by
          refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_right (dn 0) (abs_nonneg p)
          have := mul_le_mul_of_nonneg_right (dn 1) (abs_nonneg q)
          nlinarith
        have e : ((y' 0 - y 0) * p + (y' 1 - y 1) * q).re = (y' 0 * p + y' 1 * q).re - (y 0 * p + y 1 * q).re := by
          rw [← Complex.sub_re]; congr 1; ring
        linarith
      have l : 3 / 4 ≤ ‖1 + y 3 * (s:ℂ)‖ := by
        have a1 : ‖y 3 * (s:ℂ)‖ ≤ 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have := (norm_le_pi_norm y 3).trans hy
          have := mul_le_mul this hs (abs_nonneg _) (by norm_num); linarith
        have := norm_sub_norm_le (1:ℂ) (-(y 3 * s))
        rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
      have u : ‖1 + y' 3 * (s:ℂ)‖ ≤ ‖1 + y 3 * (s:ℂ)‖ * Real.exp (3 * δ) := by
        have a1 : ‖1 + y' 3 * (s:ℂ)‖ ≤ ‖1 + y 3 * (s:ℂ)‖ + 2 * δ := by
          have : 1 + y' 3 * (s:ℂ) = (1 + y 3 * s) + (y' 3 - y 3) * s := by ring
          rw [this]; refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have := mul_le_mul (dn 3) hs (abs_nonneg _) δ0; linarith
        have a2 := Real.add_one_le_exp (3 * δ)
        have := mul_le_mul_of_nonneg_left a2 (norm_nonneg (1 + y 3 * (s:ℂ)))
        nlinarith
      calc _ ≤ Real.exp ((y 0 * p + y 1 * q).re + 2 * δ) * (‖1 + y 3 * (s:ℂ)‖ * Real.exp (3 * δ)) :=
            mul_le_mul (Real.exp_le_exp.2 e1) u (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [show 5 * δ = 2 * δ + 3 * δ by ring, Real.exp_add, Real.exp_add]; ring
/-- the exponent that measures a change of the field by `1` -/
def KV (ω : Hs d) (J : ℕ) : ℝ := 5 * KK ω + 8 * (d ^ 2 * J)
lemma KK0 (ω : Hs d) : 0 ≤ KK ω := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
/-- **the density at two fields** -/
theorem w_rat (P : Params) (hν : |P.ν| ≤ 6) (hor : Bool) {y y' : C.Fld} (hy : ‖y‖ ≤ 1 / 8) (hy' : ‖y'‖ ≤ 1 / 8) (ω : Hs d) :
    ‖wT P hor J y' ω‖ ≤ ‖wT P hor J y ω‖ * Real.exp (‖y' - y‖ * KV ω J) := by
  unfold wT KV FH.HY.KK
  set o : ℝ := ocR J ω fun _ _ => True
  have oc : |o| ≤ 2 * (d ^ 2 * J) := by
    refine (ocR_all (J := J) ω).trans (le_of_eq ?_)
    unfold oB; rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [norm_mul, norm_mul, norm_prod, norm_prod, Complex.norm_exp, Complex.norm_exp]
  have a : ∏ i, ‖ta hor y' (ω.1.2.2 i)‖ ≤ (∏ i, ‖ta hor y (ω.1.2.2 i)‖) * Real.exp (5 * ‖y' - y‖ * ∑ i, if isMv (ω.1.2.2 i) = true then 1 else 0) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ta_rat hor hy hy' _
  have b : (y' 2 * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re ≤ (y 2 * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re + ‖y' - y‖ * (8 * (d ^ 2 * J)) := by
    have V0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
    have c : ((y' 2 - y 2) * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re ≤ ‖y' - y‖ * (8 * (d ^ 2 * J)) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (norm_le_pi_norm (y' - y) 2) ((abs_sub _ _).trans ?_) (abs_nonneg _) (norm_nonneg _)
      rw [abs_mul, abs_of_nonneg V0]; have := mul_le_mul_of_nonneg_right hν V0; linarith
    rw [sub_mul, Complex.sub_re] at c; linarith
  calc _ ≤ ((∏ i, ‖ta hor y (ω.1.2.2 i)‖) * Real.exp (5 * ‖y' - y‖ * ∑ i, if isMv (ω.1.2.2 i) = true then 1 else 0)) * Real.exp ((y 2 * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re + ‖y' - y‖ * (8 * (d ^ 2 * J))) :=
        mul_le_mul a (Real.exp_le_exp.2 b) (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [Real.exp_add, mul_add ‖y' - y‖, Real.exp_add]
      rw [show 5 * ‖y' - y‖ * (∑ i, if isMv (ω.1.2.2 i) = true then (1:ℝ) else 0) = ‖y' - y‖ * (5 * ∑ i, if isMv (ω.1.2.2 i) = true then (1:ℝ) else 0) by ring]
      ring
lemma w_up (P : Params) (hν : |P.ν| ≤ 6) (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 10) (ω : Hs d) : ‖wT P hor J y ω‖ ≤ Real.exp (KK ω / 2 + d ^ 2 * J) := by
  have h := w_rat (J := J) P hν hor (y := 0) (y' := y) (by rw [norm_zero]; norm_num) (by linarith) ω
  rw [w_0, norm_one, one_mul, sub_zero] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have k := KK0 ω
  have V0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
  have := mul_le_mul_of_nonneg_right hy (by unfold KV; positivity : 0 ≤ KV ω J)
  unfold KV at *; linarith
lemma w_low (P : Params) (hν : |P.ν| ≤ 6) (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 10) (ω : Hs d) : Real.exp (-(KK ω / 2 + d ^ 2 * J)) ≤ ‖wT P hor J y ω‖ := by
  have h := w_rat (J := J) P hν hor (y := y) (y' := 0) (by linarith) (by rw [norm_zero]; norm_num) ω
  rw [w_0, norm_one, zero_sub, norm_neg] at h
  have k := KK0 ω
  have V0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
  have := mul_le_mul_of_nonneg_right hy (by unfold KV; positivity : 0 ≤ KV ω J)
  have h2 : Real.exp (‖y‖ * KV ω J) ≤ Real.exp (KK ω / 2 + d ^ 2 * J) := Real.exp_le_exp.2 (by unfold KV at *; linarith)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
/-- **the count moment at a field** -/
theorem mom_up {P : Params} (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 10) (G : Finset (MkB d J)) :
    ∫⁻ ω : HB d J, ‖wT P hor J y ω.1‖ₑ * er (Real.exp (KK ω.1 / 2)) ∂muB P J g G ≤ er (Real.exp ((Cm P.τ + 1) * (d ^ 2 * J))) := by
  calc _ ≤ ∫⁻ ω : HB d J, er (Real.exp (d ^ 2 * J)) * er (Real.exp (KK ω.1)) ∂muB P J g G := lintegral_mono fun ω => by
        dsimp only
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_mul (norm_nonneg _)).symm.trans_le (le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_mul (Real.exp_pos _).le).le)
        refine (mul_le_mul_of_nonneg_right (w_up (J := J) P hν hor hy ω.1) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = er (Real.exp (d ^ 2 * J)) * ∫⁻ ω : HB d J, er (Real.exp (KK ω.1)) ∂muB P J g G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ er (Real.exp (d ^ 2 * J)) * er (Real.exp (Cm P.τ * (d ^ 2 * J))) := mul_le_mul_left' (mom_all hτ hμ g0 g1 G) _
    _ = _ := by
      refine (ENNReal.ofReal_mul (Real.exp_pos _).le).symm.trans ?_
      rw [← Real.exp_add]; congr 2; ring
/-- **lower bound for the mass at a field**, from the static history and the count moment -/
theorem mass_low {P : Params} (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 10) :
    er (Real.exp (-((Cm P.τ + 3) * (d ^ 2 * J)))) ≤ ∫⁻ ω : HB d J, ‖wT P hor J y ω.1‖ₑ ∂muB P J g ∅ := by
  have V1 : (1:ℝ) ≤ d ^ 2 * J := by
    have a : (1:ℝ) ≤ d := by exact_mod_cast NeZero.one_le
    have b : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
    nlinarith [one_le_pow₀ (n := 2) a]
  have C0 : 0 ≤ Cm P.τ := by unfold Cm; positivity
  set V : ℝ := d ^ 2 * J
  set A : ℝ := 1 + Cm P.τ * V
  have pt : ∀ x : ℝ, 1 ≤ Real.exp (A / 2) * Real.exp (-(x / 2)) + Real.exp (-A) * Real.exp x := fun x => by
    rw [← Real.exp_add, ← Real.exp_add]
    rcases le_total x A with h | h
    · have := Real.one_le_exp (show 0 ≤ A / 2 + -(x / 2) by linarith); linarith [Real.exp_pos (-A + x)]
    · have := Real.one_le_exp (show 0 ≤ -A + x by linarith); linarith [Real.exp_pos (A / 2 + -(x / 2))]
  set I := ∫⁻ ω : HB d J, ‖wT P hor J y ω.1‖ₑ ∂muB P J g ∅ with hI
  have k : (1:ℝ≥0∞) ≤ er (Real.exp (A / 2 + V)) * I + er (Real.exp (-1)) := by
    calc (1:ℝ≥0∞) ≤ muB (d := d) P J g ∅ Set.univ := static_low P g
      _ = ∫⁻ ω : HB d J, 1 ∂muB P J g ∅ := by simp
      _ ≤ ∫⁻ ω : HB d J, (er (Real.exp (A / 2 + V)) * ‖wT P hor J y ω.1‖ₑ + er (Real.exp (-A)) * er (Real.exp (KK ω.1))) ∂muB P J g ∅ := lintegral_mono fun ω => by
          dsimp only
          rw [← ofReal_norm]
          have h1 : er (Real.exp (A / 2 + V)) * ENNReal.ofReal ‖wT P hor J y ω.1‖ = ENNReal.ofReal (Real.exp (A / 2 + V) * ‖wT P hor J y ω.1‖) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
          have h2 : er (Real.exp (-A)) * er (Real.exp (KK ω.1)) = ENNReal.ofReal (Real.exp (-A) * Real.exp (KK ω.1)) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
          rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.one_le_ofReal]
          refine (pt (KK ω.1)).trans (add_le_add_right ?_ _)
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w_low (J := J) P hν hor hy ω.1) (Real.exp_pos _).le)
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = er (Real.exp (A / 2 + V)) * I + er (Real.exp (-A)) * ∫⁻ ω : HB d J, er (Real.exp (KK ω.1)) ∂muB P J g ∅ := by
          have m : Measurable fun ω : HB d J => er (Real.exp (A / 2 + V)) * ‖wT P hor J y ω.1‖ₑ := ((wT_m P hor y).comp measurable_subtype_coe).enorm.const_mul _
          refine (lintegral_add_left m _).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          refine add_le_add_left ((mul_le_mul_left' (mom_all hτ hμ g0 g1 ∅) _).trans (le_of_eq ?_)) _
          refine (ENNReal.ofReal_mul (Real.exp_pos _).le).symm.trans ?_
          rw [← Real.exp_add]; congr 2; ring
  have e1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1:ℝ)
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  by_cases top : I = ⊤
  · rw [top]; exact le_top
  lift I to ℝ≥0 using top with I'
  have k2 : 1 ≤ Real.exp (A / 2 + V) * (I' : ℝ) + Real.exp (-1) := by
    have : ENNReal.ofReal 1 ≤ ENNReal.ofReal (Real.exp (A / 2 + V) * (I' : ℝ) + Real.exp (-1)) := by
      rw [ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]; exact k
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have k3 : Real.exp (-((Cm P.τ + 3) * V)) ≤ I' := by
    have h1 : 1 / 2 ≤ Real.exp (A / 2 + V) * (I' : ℝ) := by linarith
    have h2 : Real.exp (-((Cm P.τ + 3) * V)) * Real.exp (A / 2 + V) ≤ 1 / 2 := by
      rw [← Real.exp_add]; refine (Real.exp_le_exp.2 ?_).trans e1
      simp only [A]; nlinarith [mul_nonneg C0 (by linarith : 0 ≤ V)]
    have := h2.trans h1
    rw [mul_comm (Real.exp (A / 2 + V))] at this
    exact le_of_mul_le_mul_right this (Real.exp_pos _)
  show ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal k3
#print axioms w_rat
#print axioms mom_up
#print axioms mass_low
end FH.TR9
