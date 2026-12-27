/-
FH.W13L_Lists. The sum over nonempty lists in an arbitrary jet norm Jet.nm, abstract model (v27 l. 2290). From a majorant
`FH.HY.Maj` of the norm of the jet of the weight: one list costs at most the constant times the product of the
books of the allowances (`list_nm`), and all nonempty lists together exp b - 1 (`lists_nm`). No measurability in the
auxiliary variables is needed, because the lower integral is superadditive.
-/
import FH.W13L_Integral
import FH.HY_Top
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.R5 FH.R6 FH.PF FH.PB FH.HY
open FH.C86Z (IntJ intJ sumJ)
local notation "er" => ENNReal.ofReal

section norm
variable {α : Type} [Fintype α] [ν : Wt α]
theorem er_nw (i : ν.I) (A : Jet α) : er (Jet.nw i A) = ∑ u, er (ν.w i u) * ‖A u‖ₑ := by
  unfold Jet.nw
  rw [ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (ν.nn i u) (norm_nonneg _)]
  exact Finset.sum_congr rfl fun u _ => by rw [ENNReal.ofReal_mul (ν.nn i u), ofReal_norm]

theorem sup_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_left ih _).trans (le_lintegral_add _ _)

/-- the norm of an integral, without measurability -/
theorem er_intJ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Jet α) :
    er (Jet.nm (intJ μ F)) ≤ ∫⁻ ω, er (Jet.nm (F ω)) ∂μ := by
  obtain ⟨i,h⟩ := Jet.nm_at (intJ μ F)
  rw [h, er_nw]
  calc _ ≤ ∑ u, ∫⁻ ω, er (ν.w i u) * ‖F ω u‖ₑ ∂μ := Finset.sum_le_sum fun u _ => by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_left' (enorm_integral_le_lintegral_enorm _) _
    _ ≤ ∫⁻ ω, ∑ u, er (ν.w i u) * ‖F ω u‖ₑ ∂μ := sup_add μ _ _
    _ ≤ _ := lintegral_mono fun ω => by
        dsimp only
        rw [← er_nw]; exact ENNReal.ofReal_le_ofReal (Jet.nw_le i _)

theorem er_sumJ {ι : Type*} (g : ι → Jet α) : er (Jet.nm (sumJ g)) ≤ ∑' i, er (Jet.nm (g i)) := by
  by_cases t : ∑' i, er (Jet.nm (g i)) = ⊤
  · rw [t]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal (Jet.nm_sumJ g fun T => ?_).1
    refine (ENNReal.ofReal_le_iff_le_toReal t).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Jet.nm_nn _]
    exact ENNReal.sum_le_tsum T

theorem summ_er {ι : Type*} (g : ι → Jet α) (t : ∑' i, er (Jet.nm (g i)) ≠ ⊤) : FH.C86Z.Summ g :=
  (Jet.nm_sumJ g (B := (∑' i, er (Jet.nm (g i))).toReal) fun T => by
    refine (ENNReal.ofReal_le_iff_le_toReal t).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Jet.nm_nn _]
    exact ENNReal.sum_le_tsum T).2
end norm

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀)

include hM in
set_option maxHeartbeats 1000000 in
/-- **one list** -/
theorem list_nm (hk : OkC ok) {E : M.Hist → ML M → ℂ} {Zb : ℝ≥0∞} {y : Fld} {r₀ r₁ Ct ct : ℝ} (hT : Maj M ok g E Zb r₀ r₁ Ct ct)
    (mE : ∀ G, Measurable fun ω => ‖E ω G‖ₑ) (fin : ∀ G, IsFiniteMeasure (M.mu g G))
    {n : ℕ} {L : Fin n → Label M g} {κ κ' c₀ : ℝ} (h0 : 0 ≤ r₀) (h1 : Ct ≤ κ') (h2 : c₀ ≤ ct)
    (hL : ∀ i, TL mG agree κ y r₀ r₁ (L i)) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S)
    (H : ∀ i, M.Hist → ML M → (L i).Θ₀ → (L i).Smp → Jet α) (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hb : ∀ i, ∀ᵐ θ ∂(L i).π, ∀ ω G, (H i ω G θ.1 θ.2).nm ≤ A i * Real.exp (-(κ' * M.kE ((L i).marks θ.1))) * (L i).ind ω G θ.2)
    (hl : ∀ i ω G θ s, H i ω G θ s ≠ 0 → ok (L i).S ((L i).marks θ) ∧ FH.R6.CN.MSep M ((L i).marks θ) (L i).x (L i).r)
    (V : M.Hist → ML M → Jet α) (hV : ∀ G, (∃ X, ok X G) → ∀ᵐ ω ∂M.mu g G, er (V ω G).nm ≤ ‖E ω G‖ₑ) :
    ∫⁻ θ, ∫⁻ ω, er (Jet.nm (V ω (unM L θ) * ∏ i, H i ω (unM L θ) (θ i).1 (θ i).2)) ∂M.mu g (unM L θ) ∂piM L ≤
      Zb * ∏ i, er (A i * Real.exp (-(c₀ * (L i).fsum))) := by
  haveI := fun i => (hL i).p0
  haveI := fun i => (hL i).lo.prob
  haveI : ∀ i k, IsProbabilityMeasure (M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))) := fun i => (hL i).tp
  let Cc : (∀ i, (L i).Θ₀) → ℝ≥0∞ := fun a => ∏ i, er (A i * Real.exp (-(κ' * M.kE ((L i).marks (a i)))))
  let GG : (∀ i, (L i).Θ₀) → ML M := fun a => Finset.univ.biUnion fun i => (L i).marks (a i)
  have oku : ∀ (θ : ∀ i, (L i).Θ) (ω : M.Hist), ∏ i, H i ω (unM L θ) (θ i).1 (θ i).2 ≠ 0 →
      (∃ X, ok X (unM L θ)) ∧ FH.R6.CN.MSep M (unM L θ) (jl L).x (jl L).r := fun θ ω h => by
    have nz : ∀ i, H i ω (unM L θ) (θ i).1 (θ i).2 ≠ 0 := fun i h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hi := fun i => (hl i ω _ (θ i).1 (θ i).2 (nz i)).1
    have key : ∀ I : Finset (Fin n), ok (I.biUnion fun i => (L i).S) (I.biUnion fun i => (L i).marks (θ i).1) := fun I => by
      induction I using Finset.induction_on with
      | empty => simpa using hk.empty
      | insert i I hi' ih =>
        rw [Finset.biUnion_insert, Finset.biUnion_insert]
        refine hk.union _ _ _ _ ?_ (hi i) ih
        exact (Finset.disjoint_biUnion_right _ _ _).2 fun k hk' => hd i k fun e => hi' (e ▸ hk')
    refine ⟨⟨_, key Finset.univ⟩, ?_⟩
    rintro ⟨i, a⟩ z hz hm
    obtain ⟨k, _, hkz⟩ := Finset.mem_biUnion.mp hz
    by_cases he : i = k
    · subst k
      exact (hl i ω (unM L θ) (θ i).1 (θ i).2 (nz i)).2 a z hkz hm
    · exact ((Finset.disjoint_left.mp (hd i k he) ((hL i).res a hm)) ((hL k).lo.inside (θ k).1 z hkz)).elim
  let In : (∀ i, (L i).Θ) → ℝ≥0∞ := fun θ => if (∃ X, ok X (GG fun i => (θ i).1)) ∧ FH.R6.CN.MSep M (GG fun i => (θ i).1) (jl L).x (jl L).r then Cc (fun i => (θ i).1) * ∫⁻ ω, ‖E ω (GG fun i => (θ i).1)‖ₑ * ∏ i, er ((L i).ind ω (GG fun i => (θ i).1) (θ i).2) ∂M.mu g (GG fun i => (θ i).1) else 0
  have b1 : ∀ᵐ θ ∂piM L, ∫⁻ ω, er (Jet.nm (V ω (unM L θ) * ∏ i, H i ω (unM L θ) (θ i).1 (θ i).2)) ∂M.mu g (unM L θ) ≤ In θ := by
    filter_upwards [ae_L (fun i => (hL i).lo) hb] with θ h
    by_cases o : (∃ X, ok X (GG fun i => (θ i).1)) ∧ FH.R6.CN.MSep M (GG fun i => (θ i).1) (jl L).x (jl L).r
    · simp only [In, if_pos o]
      have ct : Cc (fun i => (θ i).1) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ ct]
      refine lintegral_mono_ae ?_
      filter_upwards [hV _ o.1] with ω hv
      have p : er (Jet.nm (∏ i, H i ω (unM L θ) (θ i).1 (θ i).2)) ≤ ∏ i, er (Jet.nm (H i ω (unM L θ) (θ i).1 (θ i).2)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => Jet.nm_nn _]
        exact ENNReal.ofReal_le_ofReal (Jet.nm_prod _ _)
      have q : ∏ i, er (Jet.nm (H i ω (unM L θ) (θ i).1 (θ i).2)) ≤ Cc (fun i => (θ i).1) * ∏ i, er ((L i).ind ω (unM L θ) (θ i).2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod' fun i _ => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (hA i) (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (h i ω _)
      calc _ ≤ er (V ω (unM L θ)).nm * er (Jet.nm (∏ i, H i ω (unM L θ) (θ i).1 (θ i).2)) := by
            rw [← ENNReal.ofReal_mul (Jet.nm_nn _)]; exact ENNReal.ofReal_le_ofReal (Jet.nm_mul _ _)
        _ ≤ ‖E ω (unM L θ)‖ₑ * (Cc (fun i => (θ i).1) * ∏ i, er ((L i).ind ω (unM L θ) (θ i).2)) := mul_le_mul' hv (p.trans q)
        _ = _ := mul_left_comm _ _ _
    · have z : ∀ ω, ∏ i, H i ω (unM L θ) (θ i).1 (θ i).2 = 0 := fun ω => by_contra fun h => o (oku θ ω h)
      simp [z]
  refine (lintegral_mono_ae b1).trans ?_
  have mp := prPi_mp (fun i => (L i).π₀) fun i => Measure.pi fun k => M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))
  refine (le_of_eq (mp.lintegral_comp_emb (prPi _ _).measurableEmbedding In).symm).trans ?_
  refine (lintegral_prod_le _).trans ?_
  refine (lintegral_mono (g := fun _ => Zb * ∏ i, er (A i * Real.exp (-(c₀ * (L i).fsum)))) fun a => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  by_cases o : (∃ X, ok X (GG a)) ∧ FH.R6.CN.MSep M (GG a) (jl L).x (jl L).r
  · have ct' : Cc a ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
    have e : ∀ s : ∀ i, (L i).Smp, In (prPi _ _ (a, s)) = Cc a * ∫⁻ ω, ‖E ω (GG a)‖ₑ * ∏ i, er ((L i).ind ω (GG a) (s i)) ∂M.mu g (GG a) := fun s => if_pos o
    refine (le_of_eq (lintegral_congr e)).trans ?_
    haveI := fin (GG a)
    refine (le_of_eq (lintegral_const_mul' (Cc a) _ ct')).trans ((mul_le_mul_left' ((smp_eq hM L (fun i => (hL i).tp) (GG a) (M.mu g (GG a)) (mE (GG a))).trans_le (maj_J hT hL hd (GG a) o)) _).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul_left' ?_ _
    have ke : (M.kE (GG a) : ℝ) = ∑ i, (M.kE ((L i).marks (a i)) : ℝ) := by
      have := FH.R6.kE_union hM.balg (fun i => (L i).marks (a i)) fun i k h => Finset.disjoint_left.2 fun z hz hz' => Finset.disjoint_left.1 (hd i k h) ((hL i).lo.inside _ z hz) ((hL k).lo.inside _ z hz')
      exact_mod_cast this
    rw [ke]
    exact bk_le h1 h2 A (fun i => (M.kE ((L i).marks (a i)) : ℝ)) (fun i => (L i).fsum) hA (fun i => Nat.cast_nonneg _) fun i => fs0 h0 (hL i)
  · have e : ∀ s : ∀ i, (L i).Smp, In (prPi _ _ (a, s)) = 0 := fun s => if_neg o
    refine (le_of_eq (lintegral_congr e)).trans ?_
    simp

set_option maxHeartbeats 2000000 in
/-- **all nonempty lists**: any list jets bounded by products -/
theorem lists_nm {ι : Type} (J : ∀ n : ℕ, (Fin n → ι) → Jet α) (a : ι → ℝ≥0∞) {Zb : ℝ≥0∞} (hZ : Zb ≠ ⊤) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∑' x, a x ≤ er b) (hJ : ∀ n A, er (J n A).nm ≤ Zb * ∏ i, a (A i)) :
    er (Jet.nm (sumJ (fun n : ℕ => Jet.base ((n.factorial : ℂ)⁻¹) * sumJ (J n)) - sumJ (J 0))) ≤ Zb * er (Real.exp b - 1) := by
  let l : ℕ → Jet α := fun n => Jet.base ((n.factorial : ℂ)⁻¹) * sumJ (J n)
  have pw : ∀ n : ℕ, ∑' A : Fin n → ι, ∏ i, a (A i) = (∑' x, a x)^n := by
    intro n
    induction n with
    | zero => rw [tsum_eq_single default (fun A h => absurd (Subsingleton.elim A default) h)]; simp
    | succ n ih =>
      rw [← (Fin.consEquiv fun _ => ι).tsum_eq, ENNReal.tsum_prod']
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
      rw [pow_succ, mul_comm]
  have one : ∀ n, er (l n).nm ≤ Zb * er (b^n / n.factorial) := by
    intro n
    have f0 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    calc er (l n).nm ≤ er ((n.factorial : ℝ)⁻¹) * er (Jet.nm (sumJ (J n))) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 f0.le)]
          refine ENNReal.ofReal_le_ofReal ((Jet.nm_mul _ _).trans (le_of_eq ?_))
          rw [Jet.nm_base, norm_inv, Complex.norm_natCast]
      _ ≤ er ((n.factorial : ℝ)⁻¹) * (Zb * er b ^ n) := by
          refine mul_le_mul_left' ((er_sumJ _).trans ((ENNReal.tsum_le_tsum (hJ n)).trans ?_)) _
          rw [ENNReal.tsum_mul_left, pw]
          exact mul_le_mul_left' (pow_le_pow_left' hs n) _
      _ = _ := by
          rw [mul_left_comm, ← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul (inv_nonneg.2 f0.le), div_eq_inv_mul]
  have sm : Summable fun n : ℕ => b^n / n.factorial := Real.summable_pow_div_factorial b
  have ex : ∑' n : ℕ, b^n / n.factorial = Real.exp b := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have pos : ∀ n : ℕ, 0 ≤ b^n / n.factorial := fun n => by positivity
  have fin : ∑' n, er (l n).nm ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum one)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg pos sm]
    exact ENNReal.mul_ne_top hZ ENNReal.ofReal_ne_top
  have e0 : l 0 = sumJ (J 0) := by
    show Jet.base (((0:ℕ).factorial : ℂ)⁻¹) * sumJ (J 0) = _
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, show (Jet.base 1 : Jet α) = 1 from map_one Jet.scalar, one_mul]
  have e1 : sumJ l - sumJ (J 0) = sumJ fun n => l (n+1) := by
    rw [← e0]
    ext u
    show (∑' n, l n u) - l 0 u = ∑' n, l (n+1) u
    rw [(summ_er l fin u).tsum_eq_zero_add]; ring
  change er (Jet.nm (sumJ l - sumJ (J 0))) ≤ _
  rw [e1]
  refine (er_sumJ _).trans ((ENNReal.tsum_le_tsum fun n => one (n+1)).trans ?_)
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => pos (n+1)) ((summable_nat_add_iff 1).2 sm)]
  refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
  rw [← ex, sm.tsum_eq_zero_add]; simp

/-- a factor of the marks alone -/
theorem Maj.tilt {E : M.Hist → ML M → ℂ} {Zb : ℝ≥0∞} {r₀ r₁ Ct ct s : ℝ} (h : Maj M ok g E Zb r₀ r₁ Ct ct) :
    Maj M ok g (fun ω G => (Real.exp (s * M.kE G) : ℂ) * E ω G) Zb r₀ r₁ (Ct+s) ct := by
  intro G hG n x r a b p q
  have k := h G hG n x r a b p q
  have e : ‖((Real.exp (s * M.kE G) : ℝ) : ℂ)‖ₑ = er (Real.exp (s * M.kE G)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [enorm_mul, e, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' k _).trans (le_of_eq ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring

#print axioms list_nm
#print axioms lists_nm
end FH.W13.L
