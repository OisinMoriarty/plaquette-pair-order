/-
FH.PF_Tot: **(C2) for the whole volume, uniformly in the marks** (`totB`): `∫ |w_y| dμ_G ≤ K(d, J, P)` for all mark lists `G`, `0 ≤ g ≤ 1`, `|y| ≤ 1/8`. `finB`: `μ_G` is finite. No axioms, no `sorry`.
-/
import FH.PF_Mout
import FH.R6_C2w
import FH.R6_C2
import FH.PC_A25
open MeasureTheory FH.C FH.PA FH.PB FH.R6 FH.AR
open FH.PD hiding can_meas lint_val
open scoped ENNReal NNReal
open FHG (er)
set_option linter.all false
noncomputable section
namespace FH.PF
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
def oB (d J : ℕ) : ℝ := 2 * J * ((Finset.univ : Finset (Pl d)).card : ℝ)
lemma ocR_all (ω : Hs d) : |ocR J ω fun _ _ => True| ≤ oB d J := by
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  simp only [ocR, oB, if_true]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ (fun x => |∫ t in (0:ℝ)..J, ((vl ω x t).n : ℝ)|) (2 * J) fun x _ => ?_).trans (by rw [nsmul_eq_mul, mul_comm]))
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := J) (f := fun t => ((vl ω x t).n : ℝ)) (C := 2) fun t _ => by
    have h := FH.R6.n_le (vl ω x t)
    rw [Real.norm_eq_abs, abs_of_nonneg (by show (0:ℝ) ≤ ((vl ω x t).n : ℝ); exact_mod_cast h.1)]; show ((vl ω x t).n : ℝ) ≤ 2; exact_mod_cast h.2
  rwa [sub_zero, abs_of_nonneg J0, Real.norm_eq_abs] at this
theorem wT_m (P : Params) (hor : Bool) (y : Fld) : Measurable fun ω : Hs d => wT P hor J y ω := by
  unfold wT
  exact (nm_meas fun c => ∏ i, ta hor y (c.2.2 i)).mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (ocR_meas.sub_const _))))
/-- amplitude and field factor of an action -/
def Fb (P : Params) (g : ℝ) (hor : Bool) (y : Fld) (a : ℝ × Ac d) : ℝ := am P g a.2 * ‖ta hor y a.2‖
lemma am0 {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (hor : Bool) {y : Fld} (hy : ‖y‖ ≤ 1 / 8) (a : ℝ × Ac d) : 0 ≤ Fb P g hor y a := by
  obtain ⟨t, a⟩ := a
  cases a with
  | inl e =>
    have h := (Fa_free hτ g0 hor hy e).1
    unfold Fa at h
    have p : 0 < (if isMv (Sum.inl e : Ac d) = true then Real.exp 1 else 1) := by split_ifs <;> positivity
    exact nonneg_of_mul_nonneg_left h p
  | inr p => refine mul_nonneg ?_ (norm_nonneg _); show 0 ≤ if (p.2.1.getD 0) ≠ 0 then g else 1; split_ifs <;> positivity
lemma Fb_free {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) {y : Fld} (hy : ‖y‖ ≤ 1 / 8) (t : ℝ) (e : EvT d) : Fb P g hor y (t, (Sum.inl e : Ac d)) ≤ 10 * P.τ := by
  have h := (Fa_free hτ g0 hor hy e).2
  have h0 := am0 hτ g0 hor hy (t, (Sum.inl e : Ac d))
  have p : 1 ≤ (if isMv (Sum.inl e : Ac d) = true then Real.exp 1 else 1) := by split_ifs; exacts [Real.one_le_exp zero_le_one, le_rfl]
  have q : 10 * P.τ * g ^ (dnA (Sum.inl e : Ac d)).natAbs ≤ 10 * P.τ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ g0 g1)
  exact (le_mul_of_one_le_right h0 p).trans (h.trans q)
lemma Fb_mark (P : Params) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) (y : Fld) (t : ℝ) (p) : Fb P g hor y (t, (Sum.inr p : Ac d)) ≤ 1 := by
  show (if (p.2.1.getD 0) ≠ 0 then g else 1) * ‖(1:ℂ)‖ ≤ 1
  rw [norm_one, mul_one]; split_ifs; exacts [g1, le_rfl]
lemma lprod_le (f : ℝ × Ac d → ℝ) (h0 : ∀ a, 0 ≤ f a) (l : List (ℝ × Ac d)) (h : ∀ a ∈ l, f a ≤ 1) : 0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have i := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (h0 a) i.1, mul_le_one₀ (h a List.mem_cons_self) i.1 i.2⟩
lemma acs_hc (l : List (ℝ × Ac d)) (α : KT d) {n : ℕ} (ev : Fin n → EvT d) (t) : (acs (hc l α ev t)).Perm ((List.ofFn fun i => (t i, (Sum.inl (ev i) : Ac d))) ++ l) := by
  unfold hc; rw [acs_mkH']; exact skt_pm _
def eB (P : Params) (d J : ℕ) : ℝ := P.τ * |P.μ| * oB d J + 1 / 8 * (oB d J + |P.ν| * (d ^ 2 * J))
lemma ind_le {α : Type*} (s : Set α) (f : α → ℝ≥0∞) (a : α) : s.indicator f a ≤ f a := Set.indicator_le_self s f a
lemma er2 {a b c : ℝ} (hb : 0 ≤ b) (h : a * b ≤ c) : er a * ENNReal.ofReal b ≤ er c := (ENNReal.ofReal_mul' hb).symm.trans_le (ENNReal.ofReal_le_ofReal h)
theorem dens2 {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (hor : Bool) {y : Fld} (hy : ‖y‖ ≤ 1 / 8) (ω : Hs d) (C : ℝ) (hC : 0 ≤ C) (pr : (∏ i, am P g (ω.1.2.2 i)) * ∏ i, ‖ta hor y (ω.1.2.2 i)‖ ≤ C) :
    er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * ‖wT P hor J y ω‖ₑ ≤ er (C * Real.exp (eB P d J)) := by
  have oc := abs_le.1 (ocR_all (J := J) ω)
  have oc' := ocR_all (J := J) ω
  set o : ℝ := ocR J ω fun _ _ => True
  have o0 : 0 ≤ oB d J := (abs_nonneg _).trans oc'
  have e1 : P.τ * P.μ * o ≤ P.τ * |P.μ| * oB d J := (le_abs_self _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hτ]; exact mul_le_mul_of_nonneg_left oc' (by positivity))
  have e2 : (y 2 * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re ≤ 1 / 8 * (oB d J + |P.ν| * (d ^ 2 * J)) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((norm_le_pi_norm y 2).trans hy) ((abs_sub _ _).trans (add_le_add oc' ?_)) (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ d ^ 2 * J)]
  have nw : ‖wT P hor J y ω‖ = (∏ i, ‖ta hor y (ω.1.2.2 i)‖) * Real.exp (y 2 * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re := by
    unfold wT; rw [norm_mul, norm_prod, Complex.norm_exp]
  rw [← ofReal_norm_eq_enorm, nw]
  refine er2 (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le) ?_
  calc _ = ((∏ i, am P g (ω.1.2.2 i)) * ∏ i, ‖ta hor y (ω.1.2.2 i)‖) * Real.exp (P.τ * P.μ * o + (y 2 * ((o - P.ν * (d ^ 2 * J) : ℝ) : ℂ)).re) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul pr (Real.exp_le_exp.2 (add_le_add e1 e2)) (Real.exp_pos _).le (by positivity)
theorem dens_le {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) {y : Fld} (hy : ‖y‖ ≤ 1 / 8) (l : List (ℝ × Ac d)) (hl : ∀ a ∈ l, ∃ p, a.2 = Sum.inr p) (α : KT d) {n : ℕ} (ev : Fin n → EvT d) (t) :
    er ((∏ i, am P g ((hc l α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (hc l α ev t) fun _ _ => True)) * ‖wT P hor J y (hc l α ev t)‖ₑ ≤ er ((10 * P.τ) ^ n * Real.exp (eB P d J)) := by
  have pp := pr_acs (hc l α ev t) (Fb P g hor y)
  rw [((acs_hc l α ev t).map _).prod_eq, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn] at pp
  obtain ⟨m0, m1⟩ := lprod_le (Fb P g hor y) (am0 hτ g0 hor hy) l fun a ha => by
    obtain ⟨p, hp⟩ := hl a ha; obtain ⟨s, b⟩ := a; obtain rfl : b = _ := hp; exact Fb_mark P g0 g1 hor y s p
  have f1 : ∏ i, ((Fb P g hor y) ∘ fun i => (t i, (Sum.inl (ev i) : Ac d))) i ≤ (10 * P.τ) ^ n := by
    refine (Finset.prod_le_prod (fun i _ => am0 hτ g0 hor hy _) fun i _ => Fb_free hτ g0 g1 hor hy _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have pr : (∏ i, am P g ((hc l α ev t).1.2.2 i)) * ∏ i, ‖ta hor y ((hc l α ev t).1.2.2 i)‖ ≤ (10 * P.τ) ^ n := by
    rw [← Finset.prod_mul_distrib]
    exact pp.le.trans ((mul_le_mul f1 m1 m0 (by positivity)).trans_eq (mul_one _))
  exact dens2 hτ hor hy _ _ (by positivity) pr
lemma unB_inr (G : Finset (MkB d J)) : ∀ a ∈ unB G, ∃ p, a.2 = Sum.inr p := fun a ha => by
  unfold unB at ha
  obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 ha
  cases z with
  | un x u b b' s => obtain rfl := Option.some.inj hz; exact ⟨_, rfl⟩
  | ps => cases hz
  | ed => cases hz
lemma cnst (N n : ℕ) {a j e : ℝ} (ha : 0 ≤ a) (hj : 0 ≤ j) (he : 0 ≤ e) : ((N ^ n : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (a ^ n * e) * ENNReal.ofReal (j ^ n / n.factorial)) = ENNReal.ofReal ((N * a * j) ^ n / n.factorial) * ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring
lemma int_bd {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {α : Type*} (A : Set α) (Φ : α → ℝ≥0∞) (h : (Fin n → ℝ) → α) (C : ℝ≥0∞) (b : ∀ t, Φ (h t) ≤ C) : ∫⁻ t in AR.Simp n T, A.indicator Φ (h t) ≤ C * ENNReal.ofReal (T ^ n / n.factorial) := by
  refine (lintegral_mono fun t => (ind_le A Φ (h t)).trans (b t)).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact mul_le_mul_left' (FH.PC.vol_Simp n T hT) _
def tB (P : Params) (d J : ℕ) [NeZero d] : ℝ≥0∞ := ∑ _α : KT d, er (Real.exp (Fintype.card (EvT d) * (10 * P.τ) * J)) * er (Real.exp (eB P d J))
theorem tB_top (P : Params) : tB P d J ≠ ⊤ := by
  unfold tB; exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
theorem totB {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) {y : Fld} (hy : ‖y‖ ≤ 1 / 8) (G : Finset (MkB d J)) :
    ∫⁻ ω : HB d J, ‖wT P hor J y ω.1‖ₑ ∂muB P J g G ≤ tB P d J := by
  classical
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  rw [muL_eq, muL_lint P g _ (wT_m P hor y).enorm]
  unfold tB
  refine Finset.sum_le_sum fun α _ => ?_
  have k : ∀ n : ℕ, (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * ‖wT P hor J y ω‖ₑ) (hc (unB G) α ev t))
      ≤ er ((Fintype.card (EvT d) * (10 * P.τ) * J) ^ n / n.factorial) * er (Real.exp (eB P d J)) := fun n => by
    have b : ∀ ev : Fin n → EvT d, (∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * ‖wT P hor J y ω‖ₑ) (hc (unB G) α ev t))
        ≤ er ((10 * P.τ) ^ n * Real.exp (eB P d J)) * er ((J:ℝ) ^ n / n.factorial) := fun ev => by
      exact int_bd J0 _ _ (hc (unB G) α ev) _ fun t => dens_le (J := J) hτ g0 g1 hor hy (unB G) (unB_inr G) α ev t
    refine (Finset.sum_le_sum fun ev _ => b ev).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    exact cnst _ n (by positivity) J0 (Real.exp_pos _).le
  refine (ENNReal.tsum_le_tsum k).trans_eq ?_
  rw [ENNReal.tsum_mul_right, exp_sum _ (by positivity)]
theorem finB {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (G : Finset (MkB d J)) : IsFiniteMeasure (muB P J g G) := by
  refine ⟨?_⟩
  have h := totB (J := J) hτ g0 g1 false (y := 0) (by simp) G
  have e : ∀ ω : HB d J, ‖wT P false J 0 ω.1‖ₑ = 1 := fun ω => by
    have t : ∀ a : Ac d, ta false (0 : Fld) a = 1 := fun a => by cases a <;> simp [ta]
    unfold wT; simp [t]
  simp only [e, lintegral_one] at h
  exact h.trans_lt (lt_top_iff_ne_top.2 (tB_top P))
end FH.PF
#print axioms FH.PF.totB
#print axioms FH.PF.finB
