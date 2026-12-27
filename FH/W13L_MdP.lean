/-
FH.W13L_MdP. **`W14.Probe.MdP` is proved** (`mdP`): `Md5` for the path model with four probes, at rate 0 on all histories, and an
integrable majorant of the density, uniform in the mark lists, for all strengths 0 < lam ≤ l₀ = 1/(1+|B|).
`wo_ext`: the exterior density is a function of the exterior record also when a sample time is 0 or J or lies on a face (`exp_all`).
-/
import FH.W14_Probe
import FH.W13L_MdMom
import FH.C86B_Faces
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.MdP
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.PF FH.W14.Probe
open FHG (er)

variable {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {T E : Type}
  {u : T → ℝ} {ρ : ℝ → Ac d → E → ℝ} {x : Fin 4 → Coord T (Pl d) E} {lam B : ℝ}

/-- **the boundary cases**: every time in [0,J], both ends included, at which a site is read is exposed -/
theorem exp_all (Q : Box) (hl : Q.len < J) (p : Pl d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ J) (h : ¬ (inS Q p ∧ inT Q J t)) : Exp Q J p t := by
  rcases h0.eq_or_lt with rfl | h0
  · by_cases hS : inS Q p
    · refine .inr ?_
      rw [if_neg fun q => h ⟨hS,q⟩]; exact .inl (md_pos _).1
    · exact .inl hS
  · rcases h1.eq_or_lt with rfl | h1
    · by_cases hS : inS Q p
      · refine .inr ?_
        rw [if_neg fun q => h ⟨hS,(FH.C86B.inT_J Q).2 q⟩]; exact .inr (mdR_pos _).2
      · exact .inl hS
    · exact (Exp_iff Q hl p h0 h1).1 h

theorem dens_ext {Q : Box} (hl : Q.len < J) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (y : C.Fld) {ω ω' : HB d J} (s : SameE Q J ω.1 ω'.1) :
    FH.W14.Probe.dens d u x lam y (fun p t => if inS Q p ∧ inT Q J t then 0 else ((vl ω.1 p t).n : ℝ)) =
      FH.W14.Probe.dens d u x lam y (fun p t => if inS Q p ∧ inT Q J t then 0 else ((vl ω'.1 p t).n : ℝ)) := by
  have k : ∀ t p, (if inS Q p ∧ inT Q J (u t) then (0:ℝ) else ((vl ω.1 p (u t)).n : ℝ)) = if inS Q p ∧ inT Q J (u t) then 0 else ((vl ω'.1 p (u t)).n : ℝ) := fun t p => by
    split_ifs with e
    · rfl
    · rw [(ext_vl hl ω.2 ω'.2 s (hu t).1 (exp_all Q hl p (hu t).1 (hu t).2 e)).1]
  unfold FH.W14.Probe.dens
  simp only [k]

/-- the exterior density is read off the exterior record -/
theorem wo_ext {Q : Box} (hl : Q.len < J) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (y : C.Fld) {ω ω' : HB d J} {G G' : Finset (MkB d J)}
    (h : extC Q ω.1 G = extC Q ω'.1 G') : woP d J u ρ x lam Q y ω = woP d J u ρ x lam Q y ω' := by
  have s := ext_same h
  let q : ℝ × Ac d → Bool := fun a => decide (¬ inA Q J a)
  let f : ℝ × Ac d → ℂ := fun a => evw d ρ x lam y a.1 a.2
  have fl : (acs ω.1).filter q = (acs ω'.1).filter q := srt_eq ((srt_pw ω.2).filter _) ((srt_pw ω'.2).filter _) fun a => by
    rw [List.mem_filter, List.mem_filter]
    exact ⟨fun m => ⟨(s.act a (of_decide_eq_true m.2)).1 m.1, m.2⟩, fun m => ⟨(s.act a (of_decide_eq_true m.2)).2 m.1, m.2⟩⟩
  have pr : ∀ ω : Hs d, (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then 1 else evw d ρ x lam y (ω.2 i) (ω.1.2.2 i)) = (((acs ω).filter q).map f).prod := fun ω => by
    have k : ∀ l : List (ℝ × Ac d), ((l.filter q).map f).prod = (l.map fun a => if inA Q J a then 1 else f a).prod := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases m : inA Q J a
        · rw [List.filter_cons_of_neg (by simp [q, m]), ih, List.map_cons, List.prod_cons, if_pos m, one_mul]
        · rw [List.filter_cons_of_pos (by simp [q, m]), List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, if_neg m]
    rw [k]; unfold acs; rw [List.map_ofFn, List.prod_ofFn]; rfl
  unfold woP
  rw [pr, pr, fl, dens_ext (x := x) (lam := lam) hl hu y s]

theorem dens_m (y : C.Fld) : Measurable fun ω : Hs d => FH.W14.Probe.dens d u x lam y fun p t => ((vl ω p t).n : ℝ) := by
  unfold FH.W14.Probe.dens leg
  refine Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
  rcases x i with ⟨t,p⟩ | e
  · refine Complex.measurable_ofReal.comp (FH.PD.hs_meas fun c => ?_)
    exact (measurable_of_countable (fun l : Letter => (l.n : ℝ))).comp (let_m fun l => vl_j c p measurable_id measurable_const l)
  · exact measurable_const

theorem evw_m (hρ : ∀ a e, Measurable fun s => ρ s a e) (y : C.Fld) (a : Ac d) : Measurable fun s => evw d ρ x lam y s a := by
  cases a with
  | inr p => exact measurable_const
  | inl a =>
    unfold evw
    dsimp only
    split_ifs
    · refine measurable_const.add ?_
      unfold leg
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
      rcases x i with ⟨t,p⟩ | e
      · exact measurable_const
      · exact Complex.measurable_ofReal.comp (hρ _ e)
    · exact measurable_const

theorem wm (hρ : ∀ a e, Measurable fun s => ρ s a e) (y : C.Fld) : Measurable (wP d J u ρ x lam y) := by
  have pr : ∀ c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d)), Measurable fun t : Fin c.1 → ℝ => ∏ i, evw d ρ x lam y (t i) (c.2.2 i) := fun c =>
    Finset.measurable_prod _ fun i _ => (evw_m (x := x) (lam := lam) hρ y (c.2.2 i)).comp (measurable_pi_apply i)
  have h : Measurable fun ω : Hs d => FH.W14.Probe.dens d u x lam y (fun p t => ((vl ω p t).n : ℝ)) * ∏ i, evw d ρ x lam y (ω.2 i) (ω.1.2.2 i) :=
    (dens_m y).mul (FH.PD.hs_meas fun c => pr c)
  exact h.comp measurable_subtype_coe

/-- the linear form of small strengths -/
theorem leg_le (l0 : 0 ≤ lam) {y : C.Fld} (hy : ‖y‖ ≤ 1/8) {f : Coord T (Pl d) E → ℂ} {C : ℝ} (hf : ∀ i, ‖f (x i)‖ ≤ C) :
    ‖leg d x lam y f‖ ≤ lam * C := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hf 0)
  unfold leg
  refine (norm_sum_le _ _).trans ?_
  have k : ∀ i : Fin 4, ‖((lam : ℂ) * y i) * f (x i)‖ ≤ lam * (1/8) * C := fun i => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg l0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_le_pi_norm y i).trans hy) l0) (hf i) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => k i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := mul_nonneg l0 C0
  push_cast; nlinarith

theorem major (hB : ∀ s a e, |ρ s a e| ≤ B) (l0 : 0 ≤ lam) (l1 : lam * (1 + |B|) ≤ 1) {y : C.Fld} (hy : ‖y‖ ≤ 1/8) (γ : HB d J) :
    ‖wP d J u ρ x lam y γ‖ ≤ Real.exp 2 * Real.exp (FH.HY.KK γ.1) := by
  have b0 := abs_nonneg B
  have l2 : lam ≤ 1 := by nlinarith
  unfold wP
  rw [norm_mul, norm_prod]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  · unfold FH.W14.Probe.dens
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((leg_le (C := 2) l0 hy fun i => ?_).trans (by linarith)))
    rcases x i with ⟨t,p⟩ | e
    · simp only [exposure, Complex.norm_real, Real.norm_eq_abs]; generalize vl γ.1 p (u t) = l; cases l <;> norm_num [Letter.n]
    · simp [exposure]
  · unfold FH.HY.KK
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    generalize γ.1.1.2.2 i = a
    cases a with
    | inr p => simp only [evw, norm_one]; exact Real.one_le_exp (by split_ifs <;> norm_num)
    | inl a =>
      unfold evw
      dsimp only
      split_ifs with m
      · refine (norm_add_le _ _).trans ?_
        have h := leg_le (x := x) (C := |B|) l0 hy (f := eventOnly fun e => (ρ (γ.1.2 i) (.inl a) e : ℂ)) fun i => by
          rcases x i with ⟨t,p⟩ | e
          · simp [eventOnly]
          · simp only [eventOnly, Complex.norm_real, Real.norm_eq_abs]; exact (hB _ _ _).trans (le_abs_self B)
        have := Real.add_one_le_exp (1:ℝ)
        rw [norm_one]; nlinarith
      · simp

/-- **`MdP`** -/
theorem mdP : FH.W14.Probe.MdP := by
  intro P hor d J _ _ T E _ _ u ρ x B hτ hu hρ hB
  have b0 := abs_nonneg B
  refine ⟨(1+|B|)⁻¹,by positivity,fun lam l0 l1 => ?_⟩
  have l1' : lam * (1+|B|) ≤ 1 := by
    calc _ ≤ (1+|B|)⁻¹ * (1+|B|) := mul_le_mul_of_nonneg_right l1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have M := fun (y : C.Fld) (hy : ‖y‖ ≤ 1/8) (γ : HB d J) => major (u := u) (x := x) hB l0.le l1' hy γ
  let K : ℝ := Real.exp 2 * (Fintype.card (FH.R6.KT d) * momB P d J)
  have K0 : 0 ≤ K := by unfold K momB; positivity
  have mm : Measurable fun γ : HB d J => Real.exp 2 * Real.exp (FH.HY.KK γ.1) :=
    measurable_const.mul (Real.measurable_exp.comp (FH.HY.KK_m.comp measurable_subtype_coe))
  have I (G : Finset (MkB d J)) : ∫⁻ γ : HB d J, er (Real.exp 2 * Real.exp (FH.HY.KK γ.1)) ∂muB P J 0 G ≤ er K := by
    have e (γ : HB d J) : er (Real.exp 2 * Real.exp (FH.HY.KK γ.1)) = er (Real.exp 2) * er (Real.exp (FH.HY.KK γ.1)) := ENNReal.ofReal_mul (Real.exp_pos _).le
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left' (mom_mu hτ le_rfl zero_le_one G) _).trans (ENNReal.ofReal_mul (Real.exp_pos _).le).symm.le
  have md := md5C (d := d) (J := J) hτ hor le_rfl zero_le_one (ys := 1/8) le_rfl
  refine ⟨⟨⟨md.ev.un,md.ev.mmu,md.ev.fin⟩,⟨⟨fun Q y γ => split d J u ρ x lam Q.1 y γ,md.cut.glue,md.cut.C1⟩,
    fun Q y ω ω' G G' h => wo_ext (cb_len Q) hu y h⟩,md.off,fun y => wm hρ y,fun y hy => ⟨K.toNNReal,fun G => ?_⟩⟩,
    fun γ => Real.exp 2 * Real.exp (FH.HY.KK γ.1),K,K0,M,fun G => ?_⟩
  · refine (lintegral_mono fun γ => ?_).trans (I G)
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (M y hy γ)
  · have p : ∀ᵐ γ ∂muB P J 0 G, 0 ≤ Real.exp 2 * Real.exp (FH.HY.KK γ.1) := ae_of_all _ fun γ => by positivity
    refine ⟨⟨mm.aestronglyMeasurable,?_⟩,?_⟩
    · rw [hasFiniteIntegral_iff_ofReal p]; exact (I G).trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae p mm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal K0 (I G)
#print axioms mdP
end FH.W13.L.MdP
