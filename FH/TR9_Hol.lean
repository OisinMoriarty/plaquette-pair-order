/-
FH.TR9_Hol: the sum (C5) at stage 0 is holomorphic along every complex line `z ↦ y₀ + z e` inside `‖y‖ ≤ 1/10` (`Zrep_line`). `rep_hol` is that of FH.HY_Trace with
an arbitrary curve `L` in place of the skew axis. No axioms, no `sorry`.
-/
import FH.HY_Trace
import FH.TR9_Wt
open MeasureTheory FH.C FH.PB FH.R6
open FH.PA hiding KT
open scoped ENNReal NNReal
open FHG (er)
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TR9
open FH.PF hiding Cm
open FH.HY
local notation "KK" => FH.HY.KK
/-- the sum (C5) at `U = 0` for a finite family of nonempty supports is holomorphic along `L` -/
theorem rep_hol {M : PM} {g : ℝ} {F : Fam M g} (L : ℂ → Fld) [Finite F.ι] {δ : ℝ} (hδ : 0 < δ) (ne : ∀ a, (F.lab a).S.Nonempty) (A0 : ∀ a, 0 ≤ (F.lab a).A)
    (fb : ∀ a ω G θ s', ∀ s ∈ Metric.ball (0:ℂ) δ, ‖(F.lab a).f ω G θ s' (L s)‖ ≤ (F.lab a).A) (fm : ∀ a G θ s' s, Measurable fun ω : M.Hist => (F.lab a).f ω G θ s' (L s))
    (fd : ∀ a ω G θ s', Differentiable ℂ fun s => (F.lab a).f ω G θ s' (L s)) (mw : ∀ s, Measurable fun ω : M.Hist => M.w (L s) ω) (wd : ∀ ω, Differentiable ℂ fun s => M.w (L s) ω)
    {W : M.Hist → ℝ} {C : ℝ} (hW : ∀ ω, ∀ s ∈ Metric.ball (0:ℂ) δ, ‖M.w (L s) ω‖ ≤ W ω) (Wi : ∀ G, Integrable W (M.mu g G) ∧ ∫ ω, W ω ∂M.mu g G ≤ C)
    (par : ∀ s ∈ Metric.ball (0:ℂ) δ, AbsC (Pot.zero M) F (L s)) : DifferentiableOn ℂ (fun s => Zrep (Pot.zero M) F (L s)) (Metric.ball 0 δ) := by
  classical
  haveI := Fintype.ofFinite F.ι
  have tz : ∀ (y : Fld) ω G, (Pot.zero M).tot y ω G = 0 := fun y ω G => by
    haveI : IsEmpty (Pot.zero M).ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty
  let T : (n : ℕ) → (Fin n → F.ι) → ℂ → ℂ := fun n A s => ∫ θ, ∫ ω, M.w (L s) ω * Complex.exp ((Pot.zero M).tot (L s) ω (unM (fun i => F.lab (A i)) θ)) * ∏ i, (F.lab (A i)).f ω (unM (fun i => F.lab (A i)) θ) (θ i).1 (θ i).2 (L s) ∂M.mu g (unM (fun i => F.lab (A i)) θ) ∂piM fun i => F.lab (A i)
  have hT : ∀ n A, DifferentiableOn ℂ (T n A) (Metric.ball 0 δ) := fun n A => by
    haveI := (par 0 (Metric.mem_ball_self hδ)).law A
    set B : ℝ := ∏ i, (F.lab (A i)).A
    have B0 : 0 ≤ B := Finset.prod_nonneg fun i _ => A0 _
    have pt : ∀ G (θ : ∀ i, (F.lab (A i)).Θ), ∀ s ∈ Metric.ball (0:ℂ) δ, ∀ ω : M.Hist, ‖M.w (L s) ω * Complex.exp ((Pot.zero M).tot (L s) ω G) * ∏ i, (F.lab (A i)).f ω G (θ i).1 (θ i).2 (L s)‖ ≤ W ω * B := fun G θ s hs ω => by
      rw [tz, Complex.exp_zero, mul_one, norm_mul, norm_prod]
      exact mul_le_mul (hW ω s hs) (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => fb _ ω G _ _ s hs) (Finset.prod_nonneg fun i _ => norm_nonneg _) ((norm_nonneg _).trans (hW ω s hs))
    have inr : ∀ θ : ∀ i, (F.lab (A i)).Θ, DifferentiableOn ℂ (fun s => ∫ ω, M.w (L s) ω * Complex.exp ((Pot.zero M).tot (L s) ω (unM (fun i => F.lab (A i)) θ)) * ∏ i, (F.lab (A i)).f ω (unM (fun i => F.lab (A i)) θ) (θ i).1 (θ i).2 (L s) ∂M.mu g (unM (fun i => F.lab (A i)) θ)) (Metric.ball 0 δ) := fun θ => by
      refine hol1 (b := fun ω => W ω * B) (fun s hs => ?_) (Filter.Eventually.of_forall fun ω => ?_) (Filter.Eventually.of_forall fun ω s hs => pt _ θ s hs ω) ((Wi _).1.mul_const B)
      · simp only [tz, Complex.exp_zero, mul_one]
        exact ((mw s).mul (Finset.measurable_prod _ fun i _ => fm _ _ _ _ s)).aestronglyMeasurable
      · simp only [tz, Complex.exp_zero, mul_one]
        exact ((wd ω).mul (Differentiable.fun_finset_prod fun i _ => fd _ ω _ _ _)).differentiableOn
    refine hol1 (b := fun _ => C * B) (fun s hs => ?_) (Filter.Eventually.of_forall inr) (Filter.Eventually.of_forall fun θ s hs => ?_) (integrable_const _)
    · exact ((par s hs).par A).1
    · refine (norm_integral_le_of_norm_le ((Wi _).1.mul_const B) (Filter.Eventually.of_forall fun ω => pt _ θ s hs ω)).trans ?_
      rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (Wi _).2 B0
  have eq : ∀ s, Zrep (Pot.zero M) F (L s) = ∑ n ∈ Finset.range (Fintype.card M.Cell + 1), ((n.factorial : ℂ)⁻¹) * ∑ A : Fin n → F.ι, if (Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S) then T n A s else 0 := fun s => by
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
  have : (fun s => Zrep (Pot.zero M) F (L s)) = _ := funext eq
  rw [this]
  refine DifferentiableOn.fun_sum fun n _ => DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun A _ => ?_) _
  split_ifs
  · exact hT n A
  · exact differentiableOn_const _
section rep
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma line_diff (y₀ e : Fld) : Differentiable ℂ fun z : ℂ => y₀ + z • e := (differentiable_const _).add (differentiable_id.smul_const e)
lemma w_line (P : Params) (hor : Bool) (ω : Hs d) (y₀ e : Fld) : Differentiable ℂ fun z : ℂ => wT P hor J (y₀ + z • e) ω := by
  have c : ∀ i, Differentiable ℂ fun z : ℂ => (y₀ + z • e) i := fun i => (differentiable_apply (𝕜 := ℂ) i).comp (line_diff y₀ e)
  unfold wT
  refine (Differentiable.fun_finset_prod fun i _ => ?_).mul (((c 2).mul_const _).cexp)
  cases h : ω.1.2.2 i with
  | inr p => exact differentiable_const _
  | inl e' => exact (((c 0).mul_const _).add ((c 1).mul_const _)).cexp.mul (((c 3).mul_const _).const_add 1)
variable {D : FH.HI.Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
theorem Zrep_line (hτ : 0 < D.τ) (hg : 0 ≤ D.g) (hP : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1)
    {y₀ e : Fld} {ρ : ℝ} (hρ : 0 < ρ) (b9 : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖y₀ + z • e‖ ≤ 1 / 10) :
    DifferentiableOn ℂ (fun z : ℂ => Zrep (Pot.zero (pmC d J P hor)) (famC (F0B b ε P hor d J κ g)) (y₀ + z • e)) (Metric.ball 0 ρ) := by
  classical
  haveI : Finite (famC (F0B b ε P hor d J κ g)).ι := inferInstanceAs (Finite {Z : Finset (Sl d × Fin J) // _})
  have b8 : ∀ z ∈ Metric.ball (0:ℂ) ρ, ‖y₀ + z • e‖ ≤ 1 / 8 := fun z hz => (b9 z hz).trans (by norm_num)
  have V0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
  let W : HB d J → ℝ := fun ω => Real.exp (KK ω.1 + d ^ 2 * J)
  have mK : Measurable W := Real.measurable_exp.comp ((KK_m.comp measurable_subtype_coe).add_const _)
  have Ki : ∀ G, Integrable W (muB P J g G) ∧ ∫ ω, W ω ∂muB P J g G ≤ Real.exp ((Cm P.τ + 1) * (d ^ 2 * J)) := fun G => by
    have h : ∫⁻ ω, er (W ω) ∂muB P J g G ≤ er (Real.exp ((Cm P.τ + 1) * (d ^ 2 * J))) := by
      have q : ∀ a b : ℝ, er (Real.exp (a + b)) = er (Real.exp b) * er (Real.exp a) := fun a b => by
        rw [add_comm, Real.exp_add]; exact ENNReal.ofReal_mul (Real.exp_pos _).le
      calc _ = ∫⁻ ω : HB d J, er (Real.exp (d ^ 2 * J)) * er (Real.exp (KK ω.1)) ∂muB P J g G := lintegral_congr fun ω => q _ _
        _ = er (Real.exp (d ^ 2 * J)) * ∫⁻ ω : HB d J, er (Real.exp (KK ω.1)) ∂muB P J g G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ er (Real.exp (d ^ 2 * J)) * er (Real.exp (Cm P.τ * (d ^ 2 * J))) := mul_le_mul_left' (mom_all hP hμ g0 g1 G) _
        _ = _ := by rw [← q]; congr 2; ring
    have i : Integrable W (muB P J g G) := by
      refine ⟨mK.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
      exact h.trans_lt ENNReal.ofReal_lt_top
    refine ⟨i, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) mK.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h
  refine rep_hol (M := pmC d J P hor) (F := famC (F0B b ε P hor d J κ g)) (fun z : ℂ => y₀ + z • e) (W := W) hρ (fun a => ?_) (fun a => ENNReal.toReal_nonneg) (fun a ω G θ s' s hs => ?_) (fun a G θ s' s => ?_) (fun a ω G θ s' => ?_)
    (fun s => (wT_m (d := d) (J := J) P hor (y₀ + s • e)).comp measurable_subtype_coe) (fun ω => w_line P hor ω.1 y₀ e) (fun ω s hs => ?_) Ki fun s hs => abs0 (d := d) (J := J) b ε P hor hτ hg hP hκ g0 g1 (b8 s hs)
  · obtain ⟨c, hc⟩ := a.2.1
    exact ⟨(c, none), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
  · exact (F0B_le b ε P hor d J hτ hg κ g a ω G θ s' (b8 s hs)).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ (kz0 _ _)))))
  · exact (f0_jm b ε hor P κ a.1 (y₀ + s • e)).comp (measurable_subtype_coe.prodMk measurable_const)
  · exact (F0B_diff b ε P hor d J κ g a ω G θ s').comp (line_diff y₀ e)
  · refine (w_up (J := J) P hν hor (b9 s hs) ω.1).trans (Real.exp_le_exp.2 ?_)
    have := KK0 ω.1; linarith
end rep
end FH.TR9
#print axioms FH.TR9.Zrep_line
