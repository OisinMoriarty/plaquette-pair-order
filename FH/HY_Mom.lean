/-
FH.HY_Mom: **the count moment on the torus, for the path model `pmC`** (Theorem C.12(c), "Count moment on the torus"; Lemma C.2): `∫ e^{K} dμ_G ≤ exp(C_m V)` for ALL mark lists, `C_m` depending on `τ` only (`|μ| ≤ 1`),
`K` = number of ordinary moves; the static lower bound `μ_∅(all) ≥ 1` (one constant history has weight 1); `|w_{ih}| ≤ e^{2h²K}`. No axioms, no `sorry`.
-/
import FH.HY_S1
import FH.PF_Md
open MeasureTheory FH.C FH.PB FH.R6 FH.AR
open FH.PA hiding KT
open FH.PD hiding can_meas lint_val
open scoped ENNReal NNReal
open FHG (er)
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HY
open FH.PF
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- number of ordinary moves (free pins and prescribed units do not count) -/
def KK (ω : Hs d) : ℝ := ∑ i, if isMv (ω.1.2.2 i) = true then 1 else 0
theorem KK_m : Measurable fun ω : Hs d => KK ω := nm_meas fun c => ∑ i, if isMv (c.2.2 i) = true then (1:ℝ) else 0
lemma ta0 (hor : Bool) (a : Ac d) : ta hor (0 : Fld) a = 1 := by cases a <;> simp [ta]
/-! ## `|w_{ih}| ≤ e^{2h²K}` -/
lemma ta_ih (hor : Bool) (h : ℝ) (a : Ac d) : ‖ta hor (e3 (Complex.I * h)) a‖ ≤ Real.exp (2 * h ^ 2 * if isMv a = true then 1 else 0) := by
  have one : (1:ℝ) ≤ Real.exp (2 * h ^ 2 * if isMv a = true then 1 else 0) := Real.one_le_exp (by split_ifs <;> positivity)
  cases a with
  | inr p => simpa [ta] using one
  | inl e =>
    have v2 : |FHG.skw hor e.1| ≤ 2 ∧ (isMv (Sum.inl e : Ac d) ≠ true → FHG.skw hor e.1 = 0) := by
      obtain ⟨e, he⟩ := e
      cases e with
      | pin x a a' => simp [FHG.skw]
      | move x h' a b a' b' =>
        refine ⟨?_, fun h => absurd rfl h⟩
        have ok : ordMove a b a' b' = true := (evo_mem.1 he).2
        have key : |a.n - a'.n| ≤ 1 := by revert ok; cases a <;> cases b <;> cases a' <;> cases b' <;> decide
        have key' : |((a.n - a'.n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast key
        unfold FHG.skw; dsimp only
        split_ifs
        · rw [abs_mul, abs_mul]; norm_num; push_cast at key'; linarith
        · rw [abs_mul, abs_mul]; norm_num; push_cast at key'; linarith
        · norm_num
    have e1 : ta hor (e3 (Complex.I * h)) (Sum.inl e : Ac d) = 1 + ((h * FHG.skw hor e.1 : ℝ) : ℂ) * Complex.I := by
      show Complex.exp ((e3 (Complex.I * h)) 0 * _ + (e3 (Complex.I * h)) 1 * _) * (1 + (e3 (Complex.I * h)) 3 * _) = _
      have z0 : (e3 (Complex.I * h)) 0 = 0 := rfl
      have z1 : (e3 (Complex.I * h)) 1 = 0 := rfl
      have z3 : (e3 (Complex.I * h)) 3 = Complex.I * h := rfl
      rw [z0, z1, z3]; push_cast; simp; ring
    rw [e1]
    by_cases mv : isMv (Sum.inl e : Ac d) = true
    · rw [if_pos mv, mul_one]
      have sq : ‖(1:ℂ) + ((h * FHG.skw hor e.1 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 + (h * FHG.skw hor e.1) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have := Complex.normSq_add_mul_I 1 (h * FHG.skw hor e.1)
        rw [Complex.ofReal_one] at this; rw [this]; ring
      have s4 : (FHG.skw hor e.1) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) v2.1 2; rw [sq_abs] at this; linarith
      have b : ‖(1:ℂ) + ((h * FHG.skw hor e.1 : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ Real.exp (2 * h ^ 2) ^ 2 := by
        rw [sq, ← Real.exp_nat_mul]
        have := Real.add_one_le_exp (((2:ℕ):ℝ) * (2 * h ^ 2))
        have : h ^ 2 * (FHG.skw hor e.1) ^ 2 ≤ h ^ 2 * 4 := mul_le_mul_of_nonneg_left s4 (sq_nonneg h)
        push_cast at *; nlinarith
      exact le_of_sq_le_sq b (Real.exp_pos _).le
    · rw [v2.2 mv]; simpa using one
theorem w_ih (P : Params) (hor : Bool) (h : ℝ) (ω : Hs d) : ‖wT P hor J (e3 (Complex.I * h)) ω‖ ≤ Real.exp (2 * h ^ 2 * KK ω) := by
  unfold wT KK
  have z2 : (e3 (Complex.I * h)) 2 = 0 := rfl
  rw [z2, zero_mul, Complex.exp_zero, mul_one, norm_prod, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ta_ih hor h _
theorem w_0 (P : Params) (hor : Bool) (ω : Hs d) : wT P hor J 0 ω = 1 := by unfold wT; simp [ta0]
/-! ## the moment -/
lemma evT_card : Fintype.card (EvT d) ≤ 528 * d ^ 2 := by
  classical
  rw [Fintype.card_coe, evo_ix]
  refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans (le_of_eq ?_))
  have l4 : Fintype.card Letter = 4 := rfl
  simp only [Ix, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ZMod.card, l4]; ring
/-- the constant: `C_m = 5284 τ + 4` -/
def Cm (τ : ℝ) : ℝ := 5282 * τ + 2
theorem mom_dens {P : Params} (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (l : List (ℝ × Ac d)) (hl : ∀ a ∈ l, ∃ p, a.2 = Sum.inr p ∧ p.2.1.isSome = true) (α : KT d) {n : ℕ} (ev : Fin n → EvT d) (t) :
    er ((∏ i, am P g ((hc l α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (hc l α ev t) fun _ _ => True)) * er (Real.exp (KK (hc l α ev t))) ≤ er ((10 * P.τ) ^ n * Real.exp (P.τ * oB d J)) := by
  have y0 : ‖(0 : Fld)‖ ≤ 1 / 8 := by rw [norm_zero]; norm_num
  let f : ℝ × Ac d → ℝ := fun a => am P g a.2 * (if isMv a.2 = true then Real.exp 1 else 1)
  have fF : ∀ a, f a = Fa P g true 0 a.2 := fun a => by simp only [f, Fa, ta0, norm_one, mul_one]
  have f0 : ∀ a, 0 ≤ f a := fun a => by
    have : 0 ≤ am P g a.2 := by have := am0 (P := P) hτ g0 true y0 a; simpa [Fb, ta0] using this
    exact mul_nonneg this (by split_ifs <;> positivity)
  have pp := pr_acs (hc l α ev t) f
  rw [((acs_hc l α ev t).map _).prod_eq, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn] at pp
  obtain ⟨m0, m1⟩ := lprod_le f f0 l fun a ha => by
    obtain ⟨p, hp, hs⟩ := hl a ha; obtain ⟨s, b⟩ := a; obtain rfl : b = _ := hp
    have nm : isMv (Sum.inr p : Ac d) ≠ true := by simp [isMv, hs]
    simp only [f, if_neg nm, mul_one]
    show (if (p.2.1.getD 0) ≠ 0 then g else 1) ≤ 1
    split_ifs; exacts [g1, le_rfl]
  have f1 : ∏ i, (f ∘ fun i => (t i, (Sum.inl (ev i) : Ac d))) i ≤ (10 * P.τ) ^ n := by
    refine (Finset.prod_le_prod (fun i _ => f0 _) fun i _ => ?_).trans (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have h := (Fa_free hτ g0 true y0 (ev i)).2
    show f _ ≤ _
    rw [fF]
    exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ g0 g1))
  have pr : (∏ i, am P g ((hc l α ev t).1.2.2 i)) * Real.exp (KK (hc l α ev t)) ≤ (10 * P.τ) ^ n := by
    have ek : Real.exp (KK (hc l α ev t)) = ∏ i, (if isMv ((hc l α ev t).1.2.2 i) = true then Real.exp 1 else 1) := by
      unfold KK; rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [ek, ← Finset.prod_mul_distrib]
    exact pp.le.trans ((mul_le_mul f1 m1 m0 (by positivity)).trans_eq (mul_one _))
  refine er2 (Real.exp_pos _).le ?_
  have oc := ocR_all (J := J) (hc l α ev t)
  have o0 := (abs_nonneg _).trans oc
  have e1 : P.τ * P.μ * ocR J (hc l α ev t) (fun _ _ => True) ≤ P.τ * oB d J := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hτ, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hμ oc (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hτ
  calc _ = ((∏ i, am P g ((hc l α ev t).1.2.2 i)) * Real.exp (KK (hc l α ev t))) * Real.exp (P.τ * P.μ * ocR J (hc l α ev t) fun _ _ => True) := by ring
    _ ≤ _ := mul_le_mul pr (Real.exp_le_exp.2 e1) (Real.exp_pos _).le (by positivity)
lemma unB_inr2 (G : Finset (MkB d J)) : ∀ a ∈ unB G, ∃ p, a.2 = Sum.inr p ∧ p.2.1.isSome = true := fun a ha => by
  unfold unB at ha
  obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 ha
  cases z with
  | un x u b b' s => obtain rfl := Option.some.inj hz; exact ⟨_, rfl, rfl⟩
  | ps => cases hz
  | ed => cases hz
/-- **the count moment** -/
theorem mom_all {P : Params} (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (G : Finset (MkB d J)) :
    ∫⁻ ω : HB d J, er (Real.exp (KK ω.1)) ∂muB P J g G ≤ er (Real.exp (Cm P.τ * (d ^ 2 * J))) := by
  classical
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have J1 : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
  rw [muL_eq, muL_lint P g _ (H := fun ω => er (Real.exp (KK ω))) (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp KK_m))]
  set B : ℝ := Real.exp (Fintype.card (EvT d) * (10 * P.τ) * J) * Real.exp (P.τ * oB d J) with hB
  have k : ∀ α : KT d, ∑' n : ℕ, (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (KK ω))) (hc (unB G) α ev t))
      ≤ er B := fun α => by
    have k : ∀ n : ℕ, (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (KK ω))) (hc (unB G) α ev t))
        ≤ er ((Fintype.card (EvT d) * (10 * P.τ) * J) ^ n / n.factorial) * er (Real.exp (P.τ * oB d J)) := fun n => by
      have b : ∀ ev : Fin n → EvT d, (∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (KK ω))) (hc (unB G) α ev t))
          ≤ er ((10 * P.τ) ^ n * Real.exp (P.τ * oB d J)) * er ((J:ℝ) ^ n / n.factorial) := fun ev => by
        exact int_bd J0 _ _ (hc (unB G) α ev) _ fun t => mom_dens (J := J) hτ hμ g0 g1 (unB G) (unB_inr2 G) α ev t
      refine (Finset.sum_le_sum fun ev _ => b ev).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      exact cnst _ n (by positivity) J0 (Real.exp_pos _).le
    refine (ENNReal.tsum_le_tsum k).trans_eq ?_
    rw [ENNReal.tsum_mul_right, exp_sum _ (by positivity), hB]
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  refine (Finset.sum_le_sum fun α _ => k α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have cK : ((Fintype.card (KT d) : ℕ) : ℝ) ≤ Real.exp (2 * d ^ 2) := by
    have : Fintype.card (KT d) = 4 ^ (d * d) := by
      show Fintype.card (Fin d × Fin d → Letter) = _
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; rfl
    rw [this]; push_cast
    have e4 : (4:ℝ) ≤ Real.exp 2 := by have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num); linarith
    calc (4:ℝ) ^ (d * d) ≤ Real.exp 2 ^ (d * d) := pow_le_pow_left₀ (by norm_num) e4 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← ENNReal.ofReal_natCast, show ENNReal.ofReal ((Fintype.card (KT d) : ℕ) : ℝ) * er B = er (((Fintype.card (KT d) : ℕ) : ℝ) * B) from (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm]
  refine ENNReal.ofReal_le_ofReal ?_
  have D0 : (0:ℝ) ≤ (d:ℝ) ^ 2 := by positivity
  have cE : ((Fintype.card (EvT d) : ℕ) : ℝ) ≤ 528 * d ^ 2 := by exact_mod_cast evT_card (d := d)
  have oE : oB d J = 2 * J * d ^ 2 := by
    unfold oB; rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  calc _ ≤ Real.exp (2 * d ^ 2) * B := mul_le_mul_of_nonneg_right cK (by positivity)
    _ = Real.exp (2 * d ^ 2 + (Fintype.card (EvT d) * (10 * P.τ) * J + P.τ * oB d J)) := by rw [hB, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by
      rw [oE]; unfold Cm
      have a : (Fintype.card (EvT d) : ℝ) * (10 * P.τ) * J ≤ 528 * d ^ 2 * (10 * P.τ) * J := by gcongr
      have b : (2:ℝ) * d ^ 2 ≤ 2 * (d ^ 2 * J) := by nlinarith
      nlinarith)
/-- **the static history**: `μ_∅(all) ≥ 1` -/
theorem static_low (P : Params) (g : ℝ) : 1 ≤ muB (d := d) P J g ∅ Set.univ := by
  classical
  have e : muB (d := d) P J g ∅ Set.univ = ∫⁻ ω : HB d J, (fun _ : Hs d => (1 : ℝ≥0∞)) ω.1 ∂muB P J g ∅ := by simp
  rw [e, muL_eq, muL_lint P g _ measurable_const]
  have u0 : unB (∅ : Finset (MkB d J)) = [] := by simp [unB]
  rw [u0]
  let α : KT d := fun _ => Letter.e
  refine le_trans ?_ (Finset.single_le_sum (f := fun α : KT d => ∑' n : ℕ, ∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * (fun _ => 1) ω) (hc [] α ev t)) (fun _ _ => zero_le _) (Finset.mem_univ α))
  refine le_trans ?_ (ENNReal.le_tsum 0)
  let ev : Fin 0 → EvT d := fun i => i.elim0
  refine le_trans ?_ (Finset.single_le_sum (f := fun ev : Fin 0 → EvT d => ∫⁻ t in AR.Simp 0 J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * (fun _ => 1) ω) (hc [] α ev t)) (fun _ _ => zero_le _) (Finset.mem_univ ev))
  have hcE : ∀ t : Fin 0 → ℝ, hc [] α ev t = (⟨⟨0, α, fun i => i.elim0⟩, fun i => i.elim0⟩ : Hs d) := fun t => by
    have : skt ((List.ofFn fun i : Fin 0 => (t i, (Sum.inl (ev i) : Ac d))) ++ []) = [] := by simp [skt]
    unfold hc; rw [this]; unfold mkH
    have g1 : (fun i : Fin ([] : List (ℝ × Ac d)).length => (([] : List (ℝ × Ac d)).get i).2) = fun i : Fin 0 => i.elim0 := funext fun i => Fin.elim0 i
    have g2 : (fun i : Fin ([] : List (ℝ × Ac d)).length => (([] : List (ℝ × Ac d)).get i).1) = fun i : Fin 0 => i.elim0 := funext fun i => Fin.elim0 i
    show (⟨⟨0, α, fun i : Fin ([] : List (ℝ × Ac d)).length => (([] : List (ℝ × Ac d)).get i).2⟩, fun i : Fin ([] : List (ℝ × Ac d)).length => (([] : List (ℝ × Ac d)).get i).1⟩ : Hs d) = _
    rw [g1, g2]
  set ω0 : Hs d := ⟨⟨0, α, fun i => i.elim0⟩, fun i => i.elim0⟩ with hω
  have v0 : ∀ x t, vl ω0 x t = .e := fun x t => by
    unfold vl; dsimp only
    rw [dif_neg]
    rintro ⟨i, -⟩; exact Fin.elim0 i
  have mem : ω0 ∈ ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}) :=
    ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, fun x => v0 x _⟩
  have val : ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * (fun _ => 1) ω) ω0 = 1 := by
    rw [Set.indicator_of_mem mem]
    have o : ocR J ω0 (fun _ _ => True) = 0 := by
      unfold ocR; simp only [v0]; simp [Letter.n]
    have p : ∏ i, am P g (ω0.1.2.2 i) = 1 := Fintype.prod_empty _
    dsimp only
    rw [o, p]; simp
  simp only [hcE, val]
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  have s : AR.Simp 0 (J:ℝ) = Set.univ := by
    ext t; simp only [AR.Simp, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [s, volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) (fun i => i.elim0)]; simp
end FH.HY
#print axioms FH.HY.w_ih
#print axioms FH.HY.mom_all
#print axioms FH.HY.static_low
