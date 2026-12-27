/-
FH.HY_Trace: the sum (C5) at stage 0 is holomorphic in the skew field for `|s| < 1/8` (`Zrep_hol`): finite sum of dominated integrals, dominating function `e^{K}` of FH.HY_Mom. No axioms, no `sorry`.
-/
import FH.HY_Mom
import FH.PF_Fin
open MeasureTheory FH.C FH.PB FH.R6
open FH.PA hiding KT
open scoped ENNReal NNReal
open FHG (er)
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HY
open FH.PF
/-! ## one variable -/
theorem hol1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℂ → α → ℂ} {b : α → ℝ} {δ : ℝ}
    (hm : ∀ s ∈ Metric.ball (0:ℂ) δ, AEStronglyMeasurable (F s) μ) (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun s => F s a) (Metric.ball 0 δ))
    (hb : ∀ᵐ a ∂μ, ∀ s ∈ Metric.ball (0:ℂ) δ, ‖F s a‖ ≤ b a) (hi : Integrable b μ) : DifferentiableOn ℂ (fun s => ∫ a, F s a ∂μ) (Metric.ball 0 δ) := by
  have mp : ∀ y ∈ Metric.ball (0:Fld) δ, y 3 ∈ Metric.ball (0:ℂ) δ := fun y hy => by
    rw [mem_ball_zero_iff] at *; exact (norm_le_pi_norm y 3).trans_lt hy
  have dp : Differentiable ℂ fun y : Fld => y 3 := differentiable_apply 3
  have h := FH.R5.hol_int (F := fun y a => F (y 3) a) (b := b) (δ := δ) (fun y hy => hm _ (mp y hy)) (hd.mono fun a ha => ha.comp dp.differentiableOn mp) (hb.mono fun a ha y hy => ha _ (mp y hy)) hi
  exact h.comp e3_diff.differentiableOn fun s hs => by rw [mem_ball_zero_iff] at *; rwa [e3_norm]
/-! ## the representation at stage 0 -/
section rep
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma w_diff (P : Params) (hor : Bool) (ω : Hs d) : Differentiable ℂ fun s => wT P hor J (e3 s) ω := by
  have e : (fun s => wT P hor J (e3 s) ω) = fun s => ∏ i, ta hor (e3 s) (ω.1.2.2 i) := funext fun s => by
    unfold wT; have z2 : (e3 s) 2 = 0 := rfl
    rw [z2, zero_mul, Complex.exp_zero, mul_one]
  rw [e]
  refine Differentiable.fun_finset_prod fun i _ => ?_
  cases h : ω.1.2.2 i with
  | inr p => exact differentiable_const _
  | inl e =>
    have : (fun s => ta hor (e3 s) (Sum.inl e : Ac d)) = fun s : ℂ => 1 + s * ((FHG.skw hor e.1 : ℝ) : ℂ) := funext fun s => by
      show Complex.exp ((e3 s) 0 * _ + (e3 s) 1 * _) * (1 + (e3 s) 3 * _) = _
      have z0 : (e3 s) 0 = 0 := rfl
      have z1 : (e3 s) 1 = 0 := rfl
      have z3 : (e3 s) 3 = s := rfl
      rw [z0, z1, z3]; simp
    rw [this]; exact (differentiable_id.mul_const _).const_add 1
lemma w_dom (P : Params) (hor : Bool) {s : ℂ} (hs : ‖s‖ ≤ 1 / 8) (ω : Hs d) : ‖wT P hor J (e3 s) ω‖ ≤ Real.exp (KK ω) := by
  unfold wT KK
  have z2 : (e3 s) 2 = 0 := rfl
  rw [z2, zero_mul, Complex.exp_zero, mul_one, norm_prod, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  have hy : ‖e3 s‖ ≤ 1 / 8 := by rwa [e3_norm]
  cases h : ω.1.2.2 i with
  | inr p => simp only [ta, norm_one]; exact Real.one_le_exp (by split_ifs <;> norm_num)
  | inl e =>
    by_cases mv : isMv (Sum.inl e : Ac d) = true
    · rw [if_pos mv]; have := Real.add_one_le_exp (1:ℝ); linarith [ta_le (d := d) hor hy e]
    · rw [if_neg mv, Real.exp_zero]
      obtain ⟨e, he⟩ := e
      cases e with
      | pin x a a' => simp [ta, FHG.skw, dpl]
      | move x h' a b a' b' => exact absurd rfl mv
variable {D : FH.HI.Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
omit [NeZero d] [NeZero J] in
/-- the sum (C5) at `U = 0` for a finite family of nonempty supports is holomorphic in the skew field -/
theorem rep_hol {M : PM} {g : ℝ} {F : Fam M g} [Finite F.ι] {δ : ℝ} (hδ : 0 < δ) (ne : ∀ a, (F.lab a).S.Nonempty) (A0 : ∀ a, 0 ≤ (F.lab a).A)
    (fb : ∀ a ω G θ s', ∀ s ∈ Metric.ball (0:ℂ) δ, ‖(F.lab a).f ω G θ s' (e3 s)‖ ≤ (F.lab a).A) (fm : ∀ a G θ s' s, Measurable fun ω : M.Hist => (F.lab a).f ω G θ s' (e3 s))
    (fd : ∀ a ω G θ s', Differentiable ℂ fun s => (F.lab a).f ω G θ s' (e3 s)) (mw : ∀ s, Measurable fun ω : M.Hist => M.w (e3 s) ω) (wd : ∀ ω, Differentiable ℂ fun s => M.w (e3 s) ω)
    {W : M.Hist → ℝ} {C : ℝ} (hW : ∀ ω, ∀ s ∈ Metric.ball (0:ℂ) δ, ‖M.w (e3 s) ω‖ ≤ W ω) (Wi : ∀ G, Integrable W (M.mu g G) ∧ ∫ ω, W ω ∂M.mu g G ≤ C)
    (par : ∀ s ∈ Metric.ball (0:ℂ) δ, AbsC (Pot.zero M) F (e3 s)) : DifferentiableOn ℂ (fun s => Zrep (Pot.zero M) F (e3 s)) (Metric.ball 0 δ) := by
  classical
  haveI := Fintype.ofFinite F.ι
  have tz : ∀ (y : Fld) ω G, (Pot.zero M).tot y ω G = 0 := fun y ω G => by
    haveI : IsEmpty (Pot.zero M).ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty
  let T : (n : ℕ) → (Fin n → F.ι) → ℂ → ℂ := fun n A s => ∫ θ, ∫ ω, M.w (e3 s) ω * Complex.exp ((Pot.zero M).tot (e3 s) ω (unM (fun i => F.lab (A i)) θ)) * ∏ i, (F.lab (A i)).f ω (unM (fun i => F.lab (A i)) θ) (θ i).1 (θ i).2 (e3 s) ∂M.mu g (unM (fun i => F.lab (A i)) θ) ∂piM fun i => F.lab (A i)
  have hT : ∀ n A, DifferentiableOn ℂ (T n A) (Metric.ball 0 δ) := fun n A => by
    haveI := (par 0 (Metric.mem_ball_self hδ)).law A
    set B : ℝ := ∏ i, (F.lab (A i)).A
    have B0 : 0 ≤ B := Finset.prod_nonneg fun i _ => A0 _
    have pt : ∀ G (θ : ∀ i, (F.lab (A i)).Θ), ∀ s ∈ Metric.ball (0:ℂ) δ, ∀ ω : M.Hist, ‖M.w (e3 s) ω * Complex.exp ((Pot.zero M).tot (e3 s) ω G) * ∏ i, (F.lab (A i)).f ω G (θ i).1 (θ i).2 (e3 s)‖ ≤ W ω * B := fun G θ s hs ω => by
      rw [tz, Complex.exp_zero, mul_one, norm_mul, norm_prod]
      exact mul_le_mul (hW ω s hs) (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => fb _ ω G _ _ s hs) (Finset.prod_nonneg fun i _ => norm_nonneg _) ((norm_nonneg _).trans (hW ω s hs))
    have inr : ∀ θ : ∀ i, (F.lab (A i)).Θ, DifferentiableOn ℂ (fun s => ∫ ω, M.w (e3 s) ω * Complex.exp ((Pot.zero M).tot (e3 s) ω (unM (fun i => F.lab (A i)) θ)) * ∏ i, (F.lab (A i)).f ω (unM (fun i => F.lab (A i)) θ) (θ i).1 (θ i).2 (e3 s) ∂M.mu g (unM (fun i => F.lab (A i)) θ)) (Metric.ball 0 δ) := fun θ => by
      refine hol1 (b := fun ω => W ω * B) (fun s hs => ?_) (Filter.Eventually.of_forall fun ω => ?_) (Filter.Eventually.of_forall fun ω s hs => pt _ θ s hs ω) ((Wi _).1.mul_const B)
      · simp only [tz, Complex.exp_zero, mul_one]
        exact ((mw s).mul (Finset.measurable_prod _ fun i _ => fm _ _ _ _ s)).aestronglyMeasurable
      · simp only [tz, Complex.exp_zero, mul_one]
        exact ((wd ω).mul (Differentiable.fun_finset_prod fun i _ => fd _ ω _ _ _)).differentiableOn
    refine hol1 (b := fun _ => C * B) (fun s hs => ?_) (Filter.Eventually.of_forall inr) (Filter.Eventually.of_forall fun θ s hs => ?_) (integrable_const _)
    · exact ((par s hs).par A).1
    · refine (norm_integral_le_of_norm_le ((Wi _).1.mul_const B) (Filter.Eventually.of_forall fun ω => pt _ θ s hs ω)).trans ?_
      rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (Wi _).2 B0
  have eq : ∀ s, Zrep (Pot.zero M) F (e3 s) = ∑ n ∈ Finset.range (Fintype.card M.Cell + 1), ((n.factorial : ℂ)⁻¹) * ∑ A : Fin n → F.ι, if (Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S) then T n A s else 0 := fun s => by
    unfold Zrep
    rw [tsum_eq_sum (s := Finset.range (Fintype.card M.Cell + 1))]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [tsum_fintype]; congr 1
    · intro n hn
      have hn : Fintype.card M.Cell < n := by simpa using hn
      have : ∀ A : Fin n → F.ι, ¬ Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S := fun A h => by
        choose c hc using fun i => ne (A i)
        have inj : Function.Injective c := fun i j hij => by
          by_contra q
          exact Finset.disjoint_left.1 (h q) (hc i) (hij ▸ hc j)
        have := Fintype.card_le_of_injective c inj
        rw [Fintype.card_fin] at this; omega
      simp only [if_neg (this _), tsum_zero, mul_zero]
  have : (fun s => Zrep (Pot.zero M) F (e3 s)) = _ := funext eq
  rw [this]
  refine DifferentiableOn.fun_sum fun n _ => DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun A _ => ?_) _
  split_ifs
  · exact hT n A
  · exact differentiableOn_const _
theorem Zrep_hol (hτ : 0 < D.τ) (hg : 0 ≤ D.g) (hP : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    DifferentiableOn ℂ (fun s => Zrep (Pot.zero (pmC d J P hor)) (famC (F0B b ε P hor d J κ g)) (e3 s)) (Metric.ball 0 (1 / 8)) := by
  classical
  haveI : Finite (famC (F0B b ε P hor d J κ g)).ι := inferInstanceAs (Finite {Z : Finset (Sl d × Fin J) // _})
  have b8 : ∀ s ∈ Metric.ball (0:ℂ) (1 / 8), ‖e3 s‖ ≤ 1 / 8 := fun s hs => by rw [e3_norm]; exact (mem_ball_zero_iff.1 hs).le
  have mK : Measurable fun ω : HB d J => Real.exp (KK ω.1) := Real.measurable_exp.comp (KK_m.comp measurable_subtype_coe)
  have Ki : ∀ G, Integrable (fun ω : HB d J => Real.exp (KK ω.1)) (muB P J g G) ∧ ∫ ω : HB d J, Real.exp (KK ω.1) ∂muB P J g G ≤ Real.exp (Cm P.τ * (d ^ 2 * J)) := fun G => by
    have h := mom_all (d := d) (J := J) hP hμ g0 g1 G
    have i : Integrable (fun ω : HB d J => Real.exp (KK ω.1)) (muB P J g G) := by
      refine ⟨mK.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
      exact h.trans_lt ENNReal.ofReal_lt_top
    refine ⟨i, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) mK.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h
  refine rep_hol (M := pmC d J P hor) (F := famC (F0B b ε P hor d J κ g)) (W := fun ω => Real.exp (KK ω.1)) (by norm_num) (fun a => ?_) (fun a => ENNReal.toReal_nonneg) (fun a ω G θ s' s hs => ?_) (fun a G θ s' s => ?_) (fun a ω G θ s' => ?_)
    (fun s => (wT_m (d := d) (J := J) P hor (e3 s)).comp measurable_subtype_coe) (fun ω => w_diff P hor ω.1) (fun ω s hs => w_dom P hor (mem_ball_zero_iff.1 hs).le ω.1) Ki fun s hs => abs0 (d := d) (J := J) b ε P hor hτ hg hP hκ g0 g1 (b8 s hs)
  · obtain ⟨c, hc⟩ := a.2.1
    exact ⟨(c, none), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
  · exact (F0B_le b ε P hor d J hτ hg κ g a ω G θ s' (b8 s hs)).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ (kz0 _ _)))))
  · exact (f0_jm b ε hor P κ a.1 (e3 s)).comp (measurable_subtype_coe.prodMk measurable_const)
  · exact (F0B_diff b ε P hor d J κ g a ω G θ s').comp e3_diff
end rep
end FH.HY
#print axioms FH.HY.Zrep_hol
