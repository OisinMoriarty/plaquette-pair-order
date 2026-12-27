/-
FH.W14_Mod. `Probe.ModP`: the class `Mod6` for the model with probes on the retained histories.
-/
import FH.W14_Asm
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.W14.Mod
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.PF FH.W14.Probe FH.W14.Crude
open FH.RiskH.NP.Part (keep moves agrees)
open FH.RiskH.NP.General (chosen)
open FHG (er)

variable {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {T E : Type}
  {u : T → ℝ} {ρ : ℝ → Ac d → E → ℝ} {x : Fin 4 → Coord T (Pl d) E} {lam : ℝ}

theorem leg_le {y : C.Fld} {f : Coord T (Pl d) E → ℂ} {M : ℝ} (hl : 0 ≤ lam) (hf : ∀ i, ‖f (x i)‖ ≤ M) : ‖leg d x lam y f‖ ≤ 4 * lam * M * ‖y‖ := by
  unfold leg
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => lam * ‖y‖ * M) fun i _ => ?_).trans (le_of_eq (by simp; ring)))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  have := norm_le_pi_norm y i
  have := norm_nonneg (f (x i))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by assumption) hl) (hf i) (by assumption) (by positivity)
theorem leg_real (y : Fin 4 → ℝ) {f : Coord T (Pl d) E → ℂ} (hf : ∀ i, (f (x i)).im = 0) : (leg d x lam (fun i => (y i : ℂ)) f).im = 0 := by
  unfold leg; rw [Complex.im_sum]; refine Finset.sum_eq_zero fun i _ => ?_
  rw [Complex.mul_im, hf, ← Complex.ofReal_mul]; simp
theorem leg_hol (f : Coord T (Pl d) E → ℂ) : Differentiable ℂ fun y : C.Fld => leg d x lam y f := by
  unfold leg
  exact Differentiable.fun_sum fun i _ => ((differentiable_apply i).const_mul _).mul_const _

/-- readout of the proxy -/
def px (u : T → ℝ) (Q : Box) (J : ℕ) (γ : Hs d) : Coord T (Pl d) E → ℂ := exposure fun t p => (C86B.proxy Q J γ p (u t) : ℂ)
theorem px_le (Q : Box) (γ : Hs d) (i : Coord T (Pl d) E) : ‖px u Q J γ i‖ ≤ 2 ∧ ((bs Q d).card = 0 → px u Q J γ i = 0) := by
  rcases i with ⟨t, p⟩ | e
  · show ‖((C86B.proxy Q J γ p (u t) : ℝ) : ℂ)‖ ≤ 2 ∧ (_ → ((C86B.proxy Q J γ p (u t) : ℝ) : ℂ) = 0)
    unfold C86B.proxy
    split_ifs with h
    · have := n_le (vl γ p (u t))
      refine ⟨?_, fun h0 => ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast this.1)]; exact_mod_cast this.2
      · have := mem_bs.2 h.1; rw [Finset.card_eq_zero.1 h0] at this; exact absurd this (Finset.notMem_empty _)
    · simp
  · simp [px, exposure]
theorem px_im (Q : Box) (γ : Hs d) (i : Coord T (Pl d) E) : (px u Q J γ i).im = 0 := by
  rcases i with ⟨t, p⟩ | e
  · exact Complex.ofReal_im _
  · rfl
/-- slope of an action -/
def sl (ρ : ℝ → Ac d → E → ℝ) (s : ℝ) (a : Ac d) : Coord T (Pl d) E → ℂ := eventOnly fun e => (ρ s a e : ℂ)
theorem sl_le {B : ℝ} (hB : ∀ s a e, |ρ s a e| ≤ B) (s : ℝ) (a : Ac d) (i : Coord T (Pl d) E) : ‖sl ρ s a i‖ ≤ |B| := by
  rcases i with ⟨t, p⟩ | e
  · simp [sl, eventOnly]
  · show ‖((ρ s a e : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hB s a e).trans (le_abs_self B)
theorem evw_eq (y : C.Fld) (s : ℝ) (a : Ac d) : evw d ρ x lam y s a = if ∃ e, a = .inl e ∧ isMv a = true then 1 + leg d x lam y (sl ρ s a) else 1 := by
  cases a with
  | inl e => simp only [evw, sl]; congr 1; simp
  | inr p => simp [evw]
theorem wi_eq (Q : Box) (y : C.Fld) (γ : HB d J) : wiP d J u ρ x lam Q y γ =
    Complex.exp (leg d x lam y (px u Q J γ.1)) * ∏ i, if inA Q J (γ.1.2 i, γ.1.1.2.2 i) then evw d ρ x lam y (γ.1.2 i) (γ.1.1.2.2 i) else 1 := rfl

/-- smallness of the strength -/
structure Sm (lam B C₅ : ℝ) : Prop where
  p : 0 < lam
  a : 8 * lam ≤ 1
  b : 8 * lam * |B| ≤ 1
  c : 8 * lam ≤ C₅
  e : 8 * lam * |B| ≤ C₅
theorem sm_ex (B : ℝ) {C₅ : ℝ} (h : 0 < C₅) : ∃ l₀ > 0, ∀ lam : ℝ, 0 < lam → lam ≤ l₀ → Sm lam B C₅ := by
  have b0 := abs_nonneg B
  refine ⟨min 1 C₅ / (8 * (1 + |B|)), by positivity, fun lam p h1 => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h1
  have m1 := h1.trans (min_le_left _ _); have m2 := h1.trans (min_le_right _ _)
  have := mul_nonneg p.le b0
  exact ⟨p, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

section bounds
variable {B C₅ : ℝ} (sm : Sm lam B C₅) (hB : ∀ s a e, |ρ s a e| ≤ B) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8)
include sm hB hy
theorem ev_exp (s : ℝ) (a : Ac d) : ∃ ζ : ℂ, evw d ρ x lam y s a = Complex.exp ζ ∧ ‖ζ‖ ≤ C₅ * ‖y‖ * (if isMv a = true then 1 else 0) := by
  have y0 := norm_nonneg y
  rw [evw_eq]
  split_ifs with h h' h'
  · have l := leg_le (x := x) (y := y) (f := sl ρ s a) sm.p.le fun i => sl_le hB s a (x i)
    have l2 : ‖leg d x lam y (sl ρ s a)‖ ≤ 1 / 2 := l.trans (by nlinarith [sm.b, mul_nonneg sm.p.le (abs_nonneg B)])
    obtain ⟨ζ, h1, h2⟩ := log1 l2
    exact ⟨ζ, h1.symm, h2.trans (by nlinarith [sm.e])⟩
  · exact absurd h.choose_spec.2 h'
  · exact ⟨0, by simp, by rw [norm_zero, mul_one]; exact mul_nonneg ((by have := sm.p; linarith : (0:ℝ) ≤ 8 * lam).trans sm.c) y0⟩
  · exact ⟨0, by simp, by simp⟩
theorem ev_le (s : ℝ) (a : Ac d) : ‖evw d ρ x lam y s a‖ ≤ FH.W14.Crude.tq a := by
  rw [evw_eq]; unfold FH.W14.Crude.tq
  split_ifs with h h' h'
  · have l := leg_le (x := x) (y := y) (f := sl ρ s a) sm.p.le fun i => sl_le hB s a (x i)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; nlinarith [sm.b, mul_nonneg sm.p.le (abs_nonneg B), norm_nonneg y]
  · exact absurd h.choose_spec.2 h'
  · simp
  · simp
/-- the majorant of (C2) -/
theorem wi_le (Q : Box) (hl : 1 ≤ Q.len) (γ : HB d J) : ‖wiP d J u ρ x lam Q y γ‖ ≤ FH.W14.Crude.wQ Q J γ.1 := by
  rw [wi_eq, norm_mul, norm_prod, mul_comm]; unfold FH.W14.Crude.wQ
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.prod_nonneg fun i _ => by split_ifs <;> [exact FH.W14.Crude.tq0 _; exact zero_le_one])
  · refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    split_ifs
    · exact ev_le sm hB hy _ _
    · simp
  · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    by_cases h0 : (bs Q d).card = 0
    · have : leg d x lam y (px u Q J γ.1) = 0 := Finset.sum_eq_zero fun i _ => by rw [(px_le Q γ.1 (x i)).2 h0, mul_zero]
      rw [this, norm_zero, h0]; simp
    · have a : (1:ℝ) ≤ ((bs Q d).card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have l := leg_le (x := x) (y := y) (f := px u Q J γ.1) sm.p.le fun i => (px_le Q γ.1 (x i)).1
      have : 4 * lam * 2 * ‖y‖ ≤ 1 := by nlinarith [sm.a, norm_nonneg y, sm.p]
      nlinarith
/-- the logarithm -/
theorem wi_chg (Q : CbB d J) (hs : 1 ≤ Q.1.s) (γ : HB d J) : ∃ ζ : ℂ, wiP d J u ρ x lam Q.1 y γ = Complex.exp ζ ∧ ‖ζ‖ ≤ C₅ * ‖y‖ * (KiB Q γ + Q.1.s ^ 3) := by
  have y0 := norm_nonneg y
  choose z z1 z2 using fun i : Fin γ.1.1.1 => ev_exp (x := x) sm hB hy (γ.1.2 i) (γ.1.1.2.2 i)
  refine ⟨leg d x lam y (px u Q.1 J γ.1) + ∑ i, (if inA Q.1 J (γ.1.2 i, γ.1.1.2.2 i) then z i else 0), ?_, ?_⟩
  · rw [wi_eq, Complex.exp_add, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact z1 i
    · exact Complex.exp_zero.symm
  · have l := leg_le (x := x) (y := y) (f := px u Q.1 J γ.1) sm.p.le fun i => (px_le Q.1 γ.1 (x i)).1
    have a : ‖∑ i, (if inA Q.1 J (γ.1.2 i, γ.1.1.2.2 i) then z i else 0)‖ ≤ C₅ * ‖y‖ * (KiB Q γ : ℝ) := by
      have c0 : 0 ≤ C₅ * ‖y‖ := mul_nonneg ((by have := sm.p; linarith : (0:ℝ) ≤ 8 * lam).trans sm.c) y0
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => C₅ * ‖y‖ * (if isMv (γ.1.1.2.2 i) = true ∧ inA Q.1 J (γ.1.2 i, γ.1.1.2.2 i) then (1:ℝ) else 0)) fun i _ => ?_).trans (le_of_eq ?_))
      · by_cases q : inA Q.1 J (γ.1.2 i, γ.1.1.2.2 i)
        · simp only [if_pos q, and_iff_left q]; exact z2 i
        · simp only [if_neg q, norm_zero]; exact mul_nonneg c0 (by split_ifs <;> norm_num)
      · rw [← Finset.mul_sum, Finset.sum_boole]; rfl
    have s3 : (1:ℝ) ≤ Q.1.s ^ 3 := one_le_pow₀ hs
    refine (norm_add_le _ _).trans ((add_le_add l a).trans ?_)
    have : 4 * lam * 2 * ‖y‖ ≤ C₅ * ‖y‖ * Q.1.s ^ 3 := by
      have k := mul_le_mul_of_nonneg_right sm.c y0
      have c0 : 0 ≤ C₅ * ‖y‖ := le_trans (by have := sm.p; positivity) k
      nlinarith
    linarith
end bounds

theorem prod_hol {ι : Type*} (s : Finset ι) {f : ι → C.Fld → ℂ} (h : ∀ i, Differentiable ℂ (f i)) : Differentiable ℂ fun y => ∏ i ∈ s, f i y := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
theorem wi_hol (Q : Box) (γ : HB d J) : Differentiable ℂ fun y : C.Fld => wiP d J u ρ x lam Q y γ := by
  simp only [wi_eq]
  refine (leg_hol _).cexp.mul (prod_hol Finset.univ
    (f := fun i (y : C.Fld) => if inA Q J (γ.1.2 i, γ.1.1.2.2 i) then evw d ρ x lam y (γ.1.2 i) (γ.1.1.2.2 i) else 1) fun i => ?_)
  dsimp only
  split_ifs
  · simp only [evw_eq]; split_ifs
    · exact (leg_hol _).const_add 1
    · exact differentiable_const _
  · exact differentiable_const _
theorem wi_real (Q : Box) (γ : HB d J) (y : Fin 4 → ℝ) : (wiP d J u ρ x lam Q (fun i => (y i : ℂ)) γ).im = 0 := by
  have key : ∀ z : ℂ, z.im = 0 ↔ z ∈ Complex.ofRealHom.fieldRange := fun z => ⟨fun h => ⟨z.re, Complex.ext rfl (by simp [h])⟩, fun ⟨r, h⟩ => by rw [← h]; exact Complex.ofReal_im r⟩
  rw [wi_eq, key]
  refine mul_mem ?_ (prod_mem fun i _ => ?_)
  · have h := leg_real (x := x) (lam := lam) y (f := px u Q J γ.1) fun i => px_im Q γ.1 (x i)
    rw [show leg d x lam (fun i => (y i : ℂ)) (px u Q J γ.1) = ((leg d x lam (fun i => (y i : ℂ)) (px u Q J γ.1)).re : ℂ) from Complex.ext rfl (by simp [h])]
    exact ⟨Real.exp (leg d x lam (fun i => (y i : ℂ)) (px u Q J γ.1)).re, Complex.ofReal_exp _⟩
  · split_ifs
    · rw [evw_eq]; split_ifs
      · refine add_mem (one_mem _) ((key _).1 (leg_real y fun i => ?_))
        rcases x i with ⟨t, p⟩ | e
        · rfl
        · exact Complex.ofReal_im _
      · exact one_mem _
    · exact one_mem _
theorem wi_zero (Q : Box) (γ : HB d J) : wiP d J u ρ x lam Q 0 γ = 1 := by
  rw [wi_eq, leg_zero, Complex.exp_zero, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  · rw [evw_eq, leg_zero, add_zero, ite_self]
  · rfl

/-! ### measurability, jointly in the cube and the history -/
theorem evw_m (hρ : ∀ a e, Measurable fun s => ρ s a e) (y : C.Fld) (a : Ac d) : Measurable fun s => evw d ρ x lam y s a := by
  simp only [evw_eq]
  split_ifs
  · refine measurable_const.add ?_
    unfold leg
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    rcases x i with ⟨t, p⟩ | e
    · exact measurable_const
    · exact Complex.measurable_ofReal.comp (hρ a e)
  · exact measurable_const
/-- the density of a cube as a function of the raw history and the box -/
def gw (d J : ℕ) [NeZero d] (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (lam : ℝ) (y : C.Fld) (p : Hs d × Box) : ℂ :=
  Complex.exp (leg d x lam y (px u p.2 J p.1)) * ∏ i, if inA p.2 J (p.1.2 i, p.1.1.2.2 i) then evw d ρ x lam y (p.1.2 i) (p.1.1.2.2 i) else 1
theorem gw_eq (Q : Box) (y : C.Fld) (γ : HB d J) : wiP d J u ρ x lam Q y γ = gw d J u ρ x lam y (γ.1, Q) := rfl
theorem prox_m (c : Nm d) (p : Pl d) (t : ℝ) : Measurable fun q : (Fin c.1 → ℝ) × Box => C86B.proxy q.2 J (⟨c, q.1⟩ : Hs d) p t := by
  unfold C86B.proxy
  have v : Measurable fun q : (Fin c.1 → ℝ) × Box => vl (⟨c, q.1⟩ : Hs d) p t :=
    measurable_to_countable' fun l => vl_j c p measurable_fst measurable_const l
  have v' := (measurable_of_countable (fun l : Letter => ((l.n : ℤ) : ℝ))).comp v
  have s1 : MeasurableSet {q : (Fin c.1 → ℝ) × Box | inS q.2 p} := measurable_snd (inS_q fun h => h p)
  have s2 : MeasurableSet {q : (Fin c.1 → ℝ) × Box | inT q.2 J t} := inT_j measurable_snd measurable_const
  exact Measurable.ite (s1.inter s2) v' measurable_const
theorem lg_m (c : Nm d) (y : C.Fld) : Measurable fun q : (Fin c.1 → ℝ) × Box => leg d x lam y (px (E := E) u q.2 J (⟨c, q.1⟩ : Hs d)) := by
  unfold leg
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  rcases x i with ⟨t, p⟩ | e
  · exact Complex.measurable_ofReal.comp (prox_m c p (u t))
  · exact measurable_const
theorem pr_m (hρ : ∀ a e, Measurable fun s => ρ s a e) (c : Nm d) (y : C.Fld) :
    Measurable fun q : (Fin c.1 → ℝ) × Box => ∏ i, if inA q.2 J (q.1 i, c.2.2 i) then evw d ρ x lam y (q.1 i) (c.2.2 i) else 1 :=
  Finset.measurable_prod _ fun i _ => Measurable.ite (inA_j c i) ((evw_m hρ y (c.2.2 i)).comp ((measurable_pi_apply i).comp measurable_fst)) measurable_const
theorem gw_m (hρ : ∀ a e, Measurable fun s => ρ s a e) (y : C.Fld) : Measurable (gw d J u ρ x lam y) :=
  hs_prod fun c => (Complex.measurable_exp.comp (lg_m (u := u) (x := x) (lam := lam) (J := J) c y)).mul (pr_m hρ c y)
theorem wi_m (hρ : ∀ a e, Measurable fun s => ρ s a e) (y : C.Fld) : Measurable fun p : CbB d J × HB d J => wiP d J u ρ x lam p.1.1 y p.2 := by
  have h := (gw_m (J := J) (u := u) (x := x) (lam := lam) hρ y).comp ((measurable_subtype_coe.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst) : Measurable fun p : CbB d J × HB d J => (p.2.1, p.1.1))
  exact h

/-! ### locality -/
theorem vl_same {ω : Hs d} {a b : ℝ} (h : ∀ i, ω.2 i ≤ a ↔ ω.2 i ≤ b) (p : Pl d) : vl ω p a = vl ω p b := by
  unfold vl; simp only [h]
open Filter Topology in
/-- a sample time of the slab can be replaced by an interior time of the slab -/
theorem near (Q : Box) (ω ω' : HB d J) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ J) (hT : inT Q J s) :
    ∃ t : ℝ, 0 < t ∧ t < J ∧ inT Q J t ∧ (∀ i, ω.1.2 i ≤ s ↔ ω.1.2 i ≤ t) ∧ ∀ i, ω'.1.2 i ≤ s ↔ ω'.1.2 i ≤ t := by
  have Jp : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  have op : ∀ᶠ t in 𝓝 s, inT Q J t := by
    have g : 0 < Q.len / 2 - |cdf J (s - (Q.t0 + Q.len / 2))| := sub_pos.2 hT
    filter_upwards [Metric.ball_mem_nhds s g] with t ht
    have a := cdf_tri (p := J) Jp (s - (Q.t0 + Q.len / 2)) (t - s)
    have b := cdf_le (p := J) Jp (t - s)
    rw [show s - (Q.t0 + Q.len / 2) + (t - s) = t - (Q.t0 + Q.len / 2) by ring] at a
    rw [Metric.mem_ball, Real.dist_eq] at ht
    show |cdf J (t - (Q.t0 + Q.len / 2))| < Q.len / 2
    linarith
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · have e : ∀ ω : HB d J, ∀ᶠ t in 𝓝[>] s, ∀ i, ω.1.2 i ≤ s ↔ ω.1.2 i ≤ t := fun ω => eventually_all.2 fun i => by
      rcases le_or_gt (ω.1.2 i) s with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact ⟨fun _ => h.trans (le_of_lt ht), fun _ => h⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with t ht; exact ⟨fun k => absurd k (not_le.2 h), fun k => absurd k (not_le.2 ht)⟩
    have q1 : ∀ᶠ t : ℝ in 𝓝[>] s, t < J := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)
    obtain ⟨t, a1, a2, a3, a4, a5⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi s) (a := s)).and (q1.and
      ((op.filter_mono nhdsWithin_le_nhds).and ((e ω).and (e ω'))))).exists
    exact ⟨t, h0.trans_lt a1, a2, a3, a4, a5⟩
  · have e : ∀ ω : HB d J, ∀ᶠ t in 𝓝[<] (J:ℝ), ∀ i, ω.1.2 i ≤ J ↔ ω.1.2 i ≤ t := fun ω => eventually_all.2 fun i => by
      have h := (ω.2.tm i).2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht; exact ⟨fun _ => le_of_lt ht, fun _ => h.le⟩
    have q1 : ∀ᶠ t : ℝ in 𝓝[<] (J:ℝ), 0 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds Jp)
    obtain ⟨t, a1, a2, a3, a4, a5⟩ := ((eventually_mem_nhdsWithin (s := Set.Iio (J:ℝ)) (a := (J:ℝ))).and (q1.and
      ((op.filter_mono nhdsWithin_le_nhds).and ((e ω).and (e ω'))))).exists
    exact ⟨t, a2, a1, a3, a4, a5⟩

theorem wi_loc (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (Q : CbB d J) (X : Finset (RC d J)) (y : C.Fld) (ω ω' : HB d J) (hQ : cls' (d := d) (J := J) Q.1 ⊆ X) (H : agB X ω ω') :
    wiP d J u ρ x lam Q.1 y ω = wiP d J u ρ x lam Q.1 y ω' := by
  have px' : px (E := E) u Q.1 J ω.1 = px u Q.1 J ω'.1 := by
    funext i
    rcases i with ⟨t, p⟩ | e
    · show ((C86B.proxy Q.1 J ω.1 p (u t) : ℝ) : ℂ) = ((C86B.proxy Q.1 J ω'.1 p (u t) : ℝ) : ℂ)
      unfold C86B.proxy
      split_ifs with h
      · obtain ⟨s, s0, s1, sT, e1, e2⟩ := near Q.1 ω ω' (hu t).1 (hu t).2 h.2
        rw [vl_same e1, vl_same e2, (H.1 p s s0 s1 (hQ (FH.R5.cell_in s0 s1 h.1 sT))).1]
      · rfl
    · rfl
  let f : ℝ × Ac d → ℂ := fun a => if inA Q.1 J a then evw d ρ x lam y a.1 a.2 else 1
  have pr : ∀ ω : HB d J, (∏ i, if inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i) then evw d ρ x lam y (ω.1.2 i) (ω.1.1.2.2 i) else 1) = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a := fun ω => by
    rw [Finset.prod_image fun i _ j _ h => FH.R5.acs_inj ω h]
  have uni : ∀ {ω : HB d J} {a}, a ∈ acs ω.1 → f a ≠ 1 → (0 < a.1 ∧ a.1 < J) ∧ ∃ u ∈ uo a.2, cellR (u.1, a.1) ∈ X := by
    intro ω a ha hf
    obtain ⟨i, hi⟩ := FH.R5.mem_acs.1 ha
    have tm := ω.2.tm i
    have ia : inA Q.1 J a := by by_contra h; exact hf (if_neg h)
    have e1 : a.1 = ω.1.2 i := by rw [← hi]
    rw [← e1] at tm
    refine ⟨tm, ?_⟩
    obtain ⟨t, b⟩ := a
    cases b with
    | inr p => exact absurd (show f (t, Sum.inr p) = 1 by show (if _ then evw d ρ x lam y t (Sum.inr p) else 1) = 1; rw [if_pos ia]; rfl) hf
    | inl e =>
      obtain ⟨u, hu⟩ : ∃ u, u ∈ uo (Sum.inl e : Ac d) := by
        unfold uo; obtain ⟨e, he⟩ := e
        cases e <;> exact ⟨_, List.mem_map_of_mem List.mem_cons_self⟩
      exact ⟨u, hu, hQ (FH.R5.cell_in tm.1 tm.2 (ia.2 u hu) ia.1)⟩
  have sub : ∀ {ω ω' : HB d J}, agB X ω ω' → ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)) ∪ Finset.univ.image (fun i => (ω'.1.2 i, ω'.1.1.2.2 i)), f a := fun {ω ω'} H => by
    refine Finset.prod_subset Finset.subset_union_left fun a ha hn => ?_
    by_contra hf
    have ha' : a ∈ acs ω'.1 := by
      rcases Finset.mem_union.1 ha with h | h
      · exact absurd h hn
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact FH.R5.mem_acs.2 ⟨i, hi⟩
    obtain ⟨tm, u, hu, hc⟩ := uni ha' hf
    have := ((H.1 u.1 a.1 tm.1 tm.2 hc).2 a.2 ⟨u, hu, rfl⟩).2 ha'
    obtain ⟨i, hi⟩ := FH.R5.mem_acs.1 this
    exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have H' : agB X ω' ω := ⟨fun x t h0 h1 hc => ⟨(H.1 x t h0 h1 hc).1.symm, fun a ha => ((H.1 x t h0 h1 hc).2 a ha).symm⟩, fun x hc => (H.2 x hc).symm⟩
  rw [wi_eq, wi_eq, px', pr ω, pr ω', sub H, sub H', Finset.union_comm]

/-! ### the class -/
theorem len1 (Q : CbB d J) : 1 ≤ Q.1.len := by
  have h := Q.2.1; have s := Q.2.2.1; unfold Box.IsCube at h
  first | linarith [h.1] | linarith [h.2.1] | linarith [h.2.2] | linarith [h.2.2.1] | linarith [h.2.2.2] | linarith [h.2.2.2.1]
abbrev KP (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (lam : ℝ) : PM :=
  keep (pmP P hor d J u ρ x lam) (chosen 0 d J)
section clauses
variable {c : Cst} {B C₅ : ℝ} {ok : Finset (pmC d J P hor).Cell → ML (pmC d J P hor) → Prop}
theorem crudeP (sm : Sm lam B C₅) (hB : ∀ s a e, |ρ s a e| ≤ B) (hτ : 0 ≤ P.τ) (hC : R6.cC2 P ≤ c.Cn) (hy : c.ys ≤ 1 / 8)
    (hok : ∀ X G, ok X G → BalB (d := d) (J := J) G) :
    Crude6 (KP P hor d J u ρ x lam) (moves (pmP P hor d J u ρ x lam) (chosen 0 d J) KiB) ok 0 c.Cn c.ys := by
  intro Q e G y oG dG hy' hs h0
  have bG : BalB (d := d) (J := J) G := by
    rcases oG with rfl | h
    · exact ⟨fun z hz => absurd hz (Finset.notMem_empty z), by simp⟩
    · exact hok _ _ h
  have s1 : 1 ≤ Q.1.s := hs
  have p6 : (0:ℝ) < Q.1.s / 6 := by linarith
  have k := FH.W14.Crude.crude_ptQ hτ le_rfl zero_le_one Q bG (fun z hz => lt_of_lt_of_le p6 (dG z hz).2) e h0
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le _)) (k.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC (by positivity)))))
  have cv := FH.RiskH.NP.General.cover 0 d J P hor
  refine (FH.RiskH.Part.lint_le cv.ms (kerC P 0 Q.1 G e) (fun ω => er (‖wiP d J u ρ x lam Q.1 y ω‖ * Real.exp (KiB Q ω)))).trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (wi_le sm hB (hy'.trans hy) Q.1 (len1 Q) ω) (Real.exp_pos _).le
theorem denP (sm : Sm lam B C₅) (hB : ∀ s a e, |ρ s a e| ≤ B) :
    Den6 (KP P hor d J u ρ x lam) (moves (pmP P hor d J u ρ x lam) (chosen 0 d J) KiB) C₅ :=
  ⟨fun Q ω => (wi_hol Q.1 ω.1).differentiableOn, fun Q ω y hy hs => wi_chg sm hB hy Q hs ω.1⟩
theorem mwi_keep {M : PM} (S : Set M.Hist) (y : C.Fld) (h : Measurable fun p : M.Cb × M.Hist => M.wi p.1 y p.2) :
    Measurable fun p : (keep M S).Cb × (keep M S).Hist => (keep M S).wi p.1 y p.2 := by
  have k : Measurable fun z : M.Cb × S => (z.1, z.2.1) := measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  exact h.comp k
theorem mwiP (hρ : ∀ a e, Measurable fun s => ρ s a e) (y : C.Fld) :
    Measurable fun p : (KP P hor d J u ρ x lam).Cb × (KP P hor d J u ρ x lam).Hist => (KP P hor d J u ρ x lam).wi p.1 y p.2 :=
  mwi_keep (M := pmP P hor d J u ρ x lam) (chosen 0 d J) y (wi_m (J := J) (u := u) (x := x) (lam := lam) hρ y)
end clauses
theorem modP : ModP := by
  intro P hor d J _ _ T E _ _ u ρ x c C₅ R₀ B ok hτ hC hy h5 hok hu hρ hB md
  obtain ⟨l₀, l0, h⟩ := sm_ex B h5
  refine ⟨l₀, l0, fun lam p hl => ?_⟩
  have sm := h lam p hl
  exact
  { rate := md.rate
    crude := crudeP sm hB hτ hC hy hok
    geo := ⟨md.geo.ball_card, md.geo.bary, md.geo.prob, md.geo.trial, md.geo.nT⟩
    bgeo := ⟨md.bgeo.dist0, md.bgeo.symm, md.bgeo.tri, md.bgeo.near, md.bgeo.ball, md.bgeo.mono⟩
    balg := ⟨md.balg.k0, md.balg.kadd, fun ω => wP_zero d J u ρ x lam ω.1, fun Q ω => wi_zero Q.1 ω.1, fun Q ω y => wi_real Q.1 ω.1 y, fun Q ω => md.balg.plain Q ω⟩
    bconn := md.bconn
    den := denP sm hB
    ms := ⟨md.ms.Kmeas, fun y => mwiP hρ y, md.ms.mext, md.ms.mcells⟩
    loc := md.loc
    gx := ⟨md.gx.cell_card, md.gx.col⟩
    lx := ⟨md.lx.amono, md.lx.arefl, fun Q X y ω ω' hX H => wi_loc hu Q X y ω.1 ω'.1 hX H, md.lx.kloc⟩
    mx := ⟨md.mx.un, md.mx.has, md.mx.mker, md.mx.mI, md.mx.kfin⟩ }
#print axioms modP
end FH.W14.Mod
