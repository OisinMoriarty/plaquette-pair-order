/-
FH.W13L_MdMom. The moment of `exp(KK)` on the torus, uniform in the mark lists, WITHOUT |P.μ| ≤ 1 (needed for `W14.Probe.MdP`).
The proof is that of `HY.mom_all` with τ|μ| in place of τ in the exponent; the constant depends on d, J, P.
-/
import FH.HY_Mom
open MeasureTheory FH.C FH.PB FH.R6 FH.AR
open FH.PA hiding KT
open FH.PD hiding can_meas lint_val
open scoped ENNReal NNReal
open FHG (er)
set_option linter.all false
noncomputable section
namespace FH.W13.L.MdP
open FH.PF FH.HY
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
def momB (P : Params) (d J : ℕ) [NeZero d] : ℝ := Real.exp (Fintype.card (EvT d) * (10 * P.τ) * J) * Real.exp (P.τ * |P.μ| * oB d J)
theorem dens_mu {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (l : List (ℝ × Ac d)) (hl : ∀ a ∈ l, ∃ p, a.2 = Sum.inr p ∧ p.2.1.isSome = true) (α : KT d) {n : ℕ} (ev : Fin n → EvT d) (t) :
    er ((∏ i, am P g ((hc l α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (hc l α ev t) fun _ _ => True)) * er (Real.exp (KK (hc l α ev t))) ≤ er ((10 * P.τ) ^ n * Real.exp (P.τ * |P.μ| * oB d J)) := by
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
      unfold FH.HY.KK; rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [ek, ← Finset.prod_mul_distrib]
    exact pp.le.trans ((mul_le_mul f1 m1 m0 (by positivity)).trans_eq (mul_one _))
  refine er2 (Real.exp_pos _).le ?_
  have oc := ocR_all (J := J) (hc l α ev t)
  have o0 := (abs_nonneg _).trans oc
  have e1 : P.τ * P.μ * ocR J (hc l α ev t) (fun _ _ => True) ≤ P.τ * |P.μ| * oB d J := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left oc (by positivity)
  calc _ = ((∏ i, am P g ((hc l α ev t).1.2.2 i)) * Real.exp (KK (hc l α ev t))) * Real.exp (P.τ * P.μ * ocR J (hc l α ev t) fun _ _ => True) := by ring
    _ ≤ _ := mul_le_mul pr (Real.exp_le_exp.2 e1) (Real.exp_pos _).le (by positivity)
theorem mom_mu {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (G : Finset (MkB d J)) :
    ∫⁻ ω : HB d J, er (Real.exp (KK ω.1)) ∂muB P J g G ≤ er (Fintype.card (KT d) * momB P d J) := by
  classical
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  rw [muL_eq, muL_lint P g _ (H := fun ω => er (Real.exp (KK ω))) (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp KK_m))]
  set B : ℝ := Real.exp (Fintype.card (EvT d) * (10 * P.τ) * J) * Real.exp (P.τ * |P.μ| * oB d J) with hB
  have k : ∀ α : KT d, ∑' n : ℕ, (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (KK ω))) (hc (unB G) α ev t))
      ≤ er B := fun α => by
    have k : ∀ n : ℕ, (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (KK ω))) (hc (unB G) α ev t))
        ≤ er ((Fintype.card (EvT d) * (10 * P.τ) * J) ^ n / n.factorial) * er (Real.exp (P.τ * |P.μ| * oB d J)) := fun n => by
      have b : ∀ ev : Fin n → EvT d, (∫⁻ t in AR.Simp n J, ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (KK ω))) (hc (unB G) α ev t))
          ≤ er ((10 * P.τ) ^ n * Real.exp (P.τ * |P.μ| * oB d J)) * er ((J:ℝ) ^ n / n.factorial) := fun ev => by
        exact int_bd J0 _ _ (hc (unB G) α ev) _ fun t => dens_mu (J := J) hτ g0 g1 (unB G) (unB_inr2 G) α ev t
      refine (Finset.sum_le_sum fun ev _ => b ev).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      exact cnst _ n (by positivity) J0 (Real.exp_pos _).le
    refine (ENNReal.tsum_le_tsum k).trans_eq ?_
    rw [ENNReal.tsum_mul_right, exp_sum _ (by positivity), hB]
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  refine (Finset.sum_le_sum fun α _ => k α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm.le
#print axioms mom_mu
end FH.W13.L.MdP
