/-
FH.PH_A11: **Lemma A.11 with the exact trace in the spin field: `FH.HY.A11` is proved** (`A11_of`), for `D` good, every even torus of side at least 4, every period, `|u| ≤ u_*`.
`term_eqU`, `zrepU`: Lemma A.10(1) with the factor `Θ_u` on the coefficients ((A27) with the same `π_Z`, `Γ_Z`, `k_Z`). The factor of the family is `ThL`: 1 by definition if `|Z| < J`; on configurations of nonzero weight this is `ThU` (item 1, `ThU_one`).
`S14x_all`: `S14x_of` of FH.HY_S14 without the premise `A11`. No axioms, no `sorry`.
-/
import FH.PH_EvtU
import FH.HY_S14
open MeasureTheory Matrix FH.C FH.AR FH.HI FH.HR FH.PA FH.PB FH.PC
open scoped ENNReal
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PH
section main
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
open Classical in
/-- one term of (C5) for the starting family with a factor on the configurations (copy of `FH.PC.term_eq`) -/
theorem term_eqU (hτ : 0 < D.τ) (κ g : ℝ) (y : C.Fld) {n : ℕ} (Z : Fin n → (F0B b ε P hor d J κ g).ι) (Q : Fin n → (𝐘).Ω → ℂ) :
    (∫ θ, ∫ ω, let G := Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1
        (pmB d P hor J).w y ω * Complex.exp ((Pot.zero (pmB d P hor J)).tot y ω G) * ∏ i, (Q i (θ i).1.1 * ((F0B b ε P hor d J κ g).lab (Z i)).f ω G (θ i).1 (θ i).2 y)
        ∂(pmB d P hor J).mu g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) ∂Measure.pi fun i => ((F0B b ε P hor d J κ g).lab (Z i)).π) =
    ∫ ω, (∏ i, swF b ε P hor d J y (ω i) * Q i (ω i)) * W20 b ε P hor d J g y ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 := by
  haveI := half_prob
  haveI pr : ∀ i, IsProbabilityMeasure (piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1) := fun i => ⟨piZ_prob (Z i).2.2.2.1 (Z i).2.2.2.2⟩
  -- (1) the integrand reads the configurations only
  have s1 : ∀ θ : ∀ i, ((F0B b ε P hor d J κ g).lab (Z i)).Θ, (∫ ω, let G := Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1
        (pmB d P hor J).w y ω * Complex.exp ((Pot.zero (pmB d P hor J)).tot y ω G) * ∏ i, (Q i (θ i).1.1 * ((F0B b ε P hor d J κ g).lab (Z i)).f ω G (θ i).1 (θ i).2 y)
        ∂(pmB d P hor J).mu g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1)) = (∏ i, Q i (θ i).1.1) * Fint b ε P hor d J κ g y (fun i => (Z i).1) fun i => (θ i).1.1 := fun θ => by
    have e0 : ∀ ω G, Complex.exp ((Pot.zero (pmB d P hor J)).tot y ω G) = 1 := fun ω G => by
      have : (Pot.zero (pmB d P hor J)).tot y ω G = 0 := tsum_empty (β := Empty)
      rw [this, Complex.exp_zero]
    have e1 : ∀ ω G i, ((F0B b ε P hor d J κ g).lab (Z i)).f ω G (θ i).1 (θ i).2 y = if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω.1 (θ i).1.1 y else 0 := fun _ _ _ => rfl
    dsimp only
    simp only [e0, e1, mul_one, Finset.prod_mul_distrib]
    unfold Fint
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_left_comm _ _ _)) ?_
    by_cases c : ∀ i, cfg b ε hor d J (Z i).1 (θ i).1.1
    · have : (pmB d P hor J).mu g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) = (pmB d P hor J).mu g (Finset.univ.biUnion fun i => mkB b ε hor d J ((θ i).1.1, false)) := by
        refine muB_congr P g fun z hz => ?_
        rw [Finset.mem_biUnion, Finset.mem_biUnion]
        refine exists_congr fun i => and_congr_right fun _ => ?_
        show z ∈ (mkB b ε hor d J (orient (θ i).1)).filter (fun z => z.cell ∈ SZr d J (Z i).1) ↔ _
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨h, -⟩
          cases z with
          | ps x j => exact absurd rfl hz
          | ed c nm hd => exact absurd rfl hz
          | un x u a a' s => exact (mem_un b ε hor d J ((θ i).1.1, false) x u a a' s).2 ((mem_un b ε hor d J (orient (θ i).1) x u a a' s).1 h)
        · intro h
          refine ⟨?_, un_cell b ε hor d J (c i).2.2 h hz⟩
          cases z with
          | ps x j => exact absurd rfl hz
          | ed c nm hd => exact absurd rfl hz
          | un x u a a' s => exact (mem_un b ε hor d J (orient (θ i).1) x u a a' s).2 ((mem_un b ε hor d J ((θ i).1.1, false) x u a a' s).1 h)
      rw [this]
    · push_neg at c; obtain ⟨i, hi⟩ := c
      have z : ∀ ω₀ : HB d J, ∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω₀.1 (θ i).1.1 y else 0) = 0 := fun ω₀ => Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      have z1 : ∀ m : Measure (HB d J), ∫ ω₀, (∏ i, Q i (θ i).1.1) * ((pmB d P hor J).w y ω₀ * ∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω₀.1 (θ i).1.1 y else 0)) ∂m = 0 := fun m => by simp only [z, mul_zero, integral_zero]
      exact (z1 _).trans (z1 _).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall s1)]
  -- (2) forget the empty lists and the bit
  let e : ∀ i, ((F0B b ε P hor d J κ g).lab (Z i)).Θ ≃ᵐ (𝐘).Ω × Bool := fun i =>
    { toFun := fun x => x.1, invFun := fun x => (x, fun e => e.elim), left_inv := fun x => Prod.ext rfl (funext fun e => e.elim), right_inv := fun x => rfl
      measurable_toFun := measurable_fst, measurable_invFun := measurable_id.prodMk (measurable_pi_lambda _ fun e => e.elim) }
  have me : ∀ i, MeasurePreserving (e i) ((F0B b ε P hor d J κ g).lab (Z i)).π ((piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1).prod ((2 : ℝ≥0∞)⁻¹ • Measure.count)) := fun i => by
    haveI : IsEmpty ((F0B b ε P hor d J κ g).lab (Z i)).nF := inferInstanceAs (IsEmpty Empty)
    haveI : IsProbabilityMeasure (Measure.pi fun j => (pmB d P hor J).trLaw (((F0B b ε P hor d J κ g).lab (Z i)).x j) (((F0B b ε P hor d J κ g).lab (Z i)).r j) ((pmB d P hor J).nT g (((F0B b ε P hor d J κ g).lab (Z i)).r j))) := by
      rw [Measure.pi_of_empty]; infer_instance
    exact measurePreserving_fst
  haveI sf : ∀ i, SigmaFinite ((F0B b ε P hor d J κ g).lab (Z i)).π := fun i => by
    haveI : IsEmpty ((F0B b ε P hor d J κ g).lab (Z i)).nF := inferInstanceAs (IsEmpty Empty)
    haveI : IsProbabilityMeasure (Measure.pi fun j => (pmB d P hor J).trLaw (((F0B b ε P hor d J κ g).lab (Z i)).x j) (((F0B b ε P hor d J κ g).lab (Z i)).r j) ((pmB d P hor J).nT g (((F0B b ε P hor d J κ g).lab (Z i)).r j))) := by
      rw [Measure.pi_of_empty]; infer_instance
    show SigmaFinite (((piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1).prod ((2 : ℝ≥0∞)⁻¹ • Measure.count)).prod _)
    infer_instance
  have mp := measurePreserving_pi _ _ me
  have s2 := mp.integral_comp (MeasurableEquiv.piCongrRight e).measurableEmbedding fun x : Fin n → (𝐘).Ω × Bool => (∏ i, Q i (x i).1) * Fint b ε P hor d J κ g y (fun i => (Z i).1) fun i => (x i).1
  refine s2.trans ?_
  refine (FH.PC.pi_fst (fun i => piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1) ((2 : ℝ≥0∞)⁻¹ • Measure.count) (fun x : Fin n → (𝐘).Ω => (∏ i, Q i (x i)) * Fint b ε P hor d J κ g y (fun i => (Z i).1) x)).trans ?_
  -- (3) the density
  haveI s3 : ∀ i, SigmaFinite ((refZ b ε hor d J (Z i).1).withDensity (rhoZ b ε P hor d J κ (Z i).1)) := fun i => by rw [← piZ_eq]; infer_instance
  simp only [piZ_eq]
  have hm : Measurable fun x : Fin n → (𝐘).Ω => ∏ i, rhoZ b ε P hor d J κ (Z i).1 (x i) := Finset.measurable_prod _ fun i _ => (rho_meas b ε P hor d J κ _).comp (measurable_pi_apply i)
  have hl : ∀ x : Fin n → (𝐘).Ω, ∏ i, rhoZ b ε P hor d J κ (Z i).1 (x i) < ⊤ := fun x => ENNReal.prod_lt_top fun i _ => by
    unfold rhoZ; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (Z i).2.2.2.1)) ENNReal.ofReal_lt_top)
  rw [pi_wd _ _ fun i => rho_meas b ε P hor d J κ _, integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall hl)]
  -- (4) almost every configuration is admissible
  have good : ∀ᵐ ω ∂Measure.pi (fun i => refZ b ε hor d J (Z i).1), ∀ i, cfg b ε hor d J (Z i).1 (ω i) := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂(refZ b ε hor d J (Z i).1), cfg b ε hor d J (Z i).1 x := by
      filter_upwards [ae_restrict_mem (μ := (𝐘).ref (J * 1)) (foot_meas (Y := 𝐘) J (Z i).1), ae_restrict_of_ae (ref_simp (𝐘) (J * 1))] with x h1 h2
      exact ⟨h1.1, by simpa using h2, h1.2.le⟩
    exact (Measure.quasiMeasurePreserving_eval (μ := fun i => refZ b ε hor d J (Z i).1) i).ae h
  refine integral_congr_ae ?_
  filter_upwards [good] with ω hω
  rw [Complex.real_smul, ENNReal.toReal_prod, Complex.ofReal_prod, mul_left_comm, Finset.prod_mul_distrib, mul_comm (∏ i, swF b ε P hor d J y (ω i)), mul_assoc]; congr 1
  unfold Fint W20
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => ?_)
  show (∏ i, ((rhoZ b ε P hor d J κ (Z i).1 (ω i)).toReal : ℂ)) * (_ * ∏ i, (if cfg b ε hor d J (Z i).1 (ω i) then f0 b ε P hor d J κ (Z i).1 ω₀.1 (ω i) y else 0)) = (∏ i, swF b ε P hor d J y (ω i)) * (_ * ∏ i, (if veto b ε hor d J ω₀.1 (ω i) then 1 else 0))
  rw [mul_left_comm, ← Finset.prod_mul_distrib, mul_left_comm (∏ i, swF b ε P hor d J y (ω i)), ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (hω i)]; exact cancel b ε P hor d J hτ (Z i).2.2.2.1 (Z i).2.2.2.2 ω₀.1 (ω i) y

open Classical in
/-- the factor of a label -/
def ThL (u : ℝ) (Z : Finset (Sl d × Fin J)) (ω : (𝐘).Ω) : ℝ := if Z.card < J then 1 else ThU b ε hor d J u ω
/-- on configurations of nonzero weight `ThL = ThU` -/
lemma ThL_eq (hD : D.Good) (u : ℝ) {Z : Finset (Sl d × Fin J)} {ω : (𝐘).Ω} (v : Valid true ω) (hf : foot 1 J ω ⊆ Z) (y : C.Fld) :
    swF b ε P hor d J y ω * (ThL b ε hor d J u Z ω : ℂ) = swF b ε P hor d J y ω * (ThU b ε hor d J u ω : ℂ) := by
  classical
  unfold ThL; split_ifs with c
  swap
  · rfl
  by_cases h : swF b ε P hor d J y ω = 0
  · rw [h, zero_mul, zero_mul]
  · rw [ThU_one b ε hor d J hD v (fun k e => h (by unfold swF; rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero]), zero_mul])) hf c u]
abbrev Tf (κ g u : ℝ) : ∀ a, ((F0B b ε P hor d J κ g).lab a).Θ₀ → ℝ := fun a θ => ThL b ε hor d J u a.1 θ.1
/-- **Lemma A.10(1) with the field** -/
theorem zrepU (hD : D.Good) (h25 : ∀ κ, A25S b ε P hor d J κ) (κ g u : ℝ) (y : C.Fld) :
    Zrep (Pot.zero _) (FH.HY.mulF (F0B b ε P hor d J κ g) (Tf b ε P hor d J κ g u)) y = MidU b ε P hor d J u g y := by
  classical
  have hτ := hD.τpos
  unfold Zrep MidU
  refine tsum_congr fun n => congrArg _ ?_
  let ι := (F0B b ε P hor d J κ g).ι
  let f : ι → CZ d J := fun Z => ⟨Z.1, Z.2.2.1⟩
  let φ : (Fin n → ι) → Fin n → CZ d J := fun Z i => f (Z i)
  have hφ : Function.Injective φ := fun Z Z' h => funext fun i => Subtype.ext (congrArg (fun q : CZ d J => q.1) (congrFun h i))
  refine Eq.trans ?_ (hφ.tsum_eq (f := fun Z : Fin n → CZ d J => if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
    ∫ ω, (∏ i, swF b ε P hor d J y (ω i) * (ThU b ε hor d J u (ω i) : ℂ)) * W20 b ε P hor d J g y ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 else 0) fun Z hZ => ?_)
  · refine tsum_congr fun Z => ?_
    have e : (Pairwise fun i j => Disjoint ((F0B b ε P hor d J κ g).lab (Z i)).S ((F0B b ε P hor d J κ g).lab (Z j)).S) ↔ Pairwise fun i j => Apart d J (φ Z i).1 (φ Z j).1 :=
      forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => SZr_disj d J _ _
    by_cases c : Pairwise fun i j => Apart d J (φ Z i).1 (φ Z j).1
    · refine (if_pos (e.2 c)).trans (Eq.trans ?_ (if_pos c).symm)
      refine (term_eqU b ε P hor d J hτ κ g y Z fun i ω => (ThL b ε hor d J u (Z i).1 ω : ℂ)).trans ?_
      have good : ∀ᵐ ω ∂Measure.pi (fun i => refZ b ε hor d J (Z i).1), ∀ i, Valid true (ω i) ∧ foot 1 J (ω i) = (Z i).1 := by
        rw [ae_all_iff]; intro i
        exact (Measure.quasiMeasurePreserving_eval (μ := fun i => refZ b ε hor d J (Z i).1) i).ae (ae_restrict_mem (μ := (𝐘).ref (J * 1)) (foot_meas (Y := 𝐘) J (Z i).1))
      refine integral_congr_ae ?_
      filter_upwards [good] with ω hω
      congr 1
      exact Finset.prod_congr rfl fun i _ => ThL_eq b ε P hor d J hD u (hω i).1 (hω i).2.le y
    · exact (if_neg fun h => c (e.1 h)).trans (if_neg c).symm
  · by_contra hr
    apply hZ; dsimp only
    have : ∃ i, GZ b ε P hor d J κ (Z i).1 = 0 := by
      by_contra c; push_neg at c
      exact hr ⟨fun i => ⟨(Z i).1, (Z i).2.1, (Z i).2, c i, h25 κ _⟩, rfl⟩
    obtain ⟨i, hi⟩ := this
    split_ifs
    · refine integral_eq_zero_of_ae ?_
      have := (Measure.quasiMeasurePreserving_eval (μ := fun i => refZ b ε hor d J (Z i).1) i).ae (sw_null b ε P hor d J hτ κ _ hi y)
      filter_upwards [this] with ω hω
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hω, zero_mul]), zero_mul]; rfl
    · rfl
/-- **"with the same `π_Z`, `Γ_Z` and `k_Z`, the coefficient with field still obeys Lemma A.10(2)"** -/
theorem f0U_le (hτ : 0 < D.τ) (hg : 0 ≤ D.g) (hε : 0 < ε) {κ u : ℝ} (hu : |u| ≤ uStar D ε) {Z : Finset (Sl d × Fin J)} (ω : Hs d) (θ : (𝐘).Ω) {y : C.Fld} (hy : ‖y‖ ≤ ysF) :
    ‖(ThL b ε hor d J u Z θ : ℂ) * f0 b ε P hor d J κ Z ω θ y‖ ≤ (GZ b ε P hor d J κ Z).toReal * Real.exp (-(κ * kZ 18 1 J Z θ)) := by
  classical
  have T0 := Tfail_nonneg (Y := 𝐘) (β := J*1) (by positivity) θ
  have g0 : 0 ≤ gtF D ε := by unfold gtF; positivity
  have t : 0 ≤ ThL b ε hor d J u Z θ ∧ ThL b ε hor d J u Z θ ≤ Real.exp (gtF D ε * Tfail (J * 1) θ / 16) := by
    unfold ThL; split_ifs
    · exact ⟨zero_le_one, Real.one_le_exp (by positivity)⟩
    · exact ⟨(Real.exp_pos _).le, ThU_le b ε hor d J hτ hg hε hu θ⟩
  unfold f0
  have h1 : ‖swF b ε P hor d J y θ / (jet (P.τ * P.μ) (J * 1) θ : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (jet_nonneg _ _ _)]
    exact div_le_one_of_le₀ (swF_le b ε P hor d J hτ hy _) (jet_nonneg _ _ _)
  have h3 : ‖(if veto b ε hor d J ω θ then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
  have p := (AR.tilt_pos (κ := κ) (Cs := 18) (τ := 1) (gt := gtF D ε) (M := J) (Z := Z) θ).le
  have q := inv_nonneg.2 p
  have h2 : ThL b ε hor d J u Z θ * (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ ≤ Real.exp (-(κ * kZ 18 1 J Z θ)) := by
    refine (mul_le_mul_of_nonneg_right t.2 q).trans (le_of_eq ?_)
    unfold AR.tilt; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg t.1, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg q]
  set G := (GZ b ε P hor d J κ Z).toReal
  have G0 : 0 ≤ G := ENNReal.toReal_nonneg
  set A := ‖swF b ε P hor d J y θ / (jet (P.τ * P.μ) (J * 1) θ : ℂ)‖
  set B := ‖(if veto b ε hor d J ω θ then 1 else 0 : ℂ)‖
  have AB : A * B ≤ 1 := mul_le_one₀ h1 (norm_nonneg _) h3
  calc _ = G * (ThL b ε hor d J u Z θ * (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹) * (A * B) := by ring
    _ ≤ G * (ThL b ε hor d J u Z θ * (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹) * 1 := mul_le_mul_of_nonneg_left AB (mul_nonneg G0 (mul_nonneg t.1 q))
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 G0
end main
/-- items 1, 2 and 3 of Lemma A.11 for the starting family on `pmC` -/
theorem spinFac_of {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} (hε : 0 < ε) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ) {u : ℝ} (hu : |u| ≤ uStar D ε) :
    FH.HY.SpinFac (FH.R6.famC (F0B b ε P hor d J κ g)) κ J (Tf b ε P hor d J κ g u) := by
  classical
  refine ⟨fun a => ?_, fun a hm θ => if_pos hm, fun a ω G θ s y hy => ?_⟩
  · have : Measurable fun ω : (Ysy b ε hor d).Ω => ThL b ε hor d J u a.1 ω := by
      unfold ThL; split_ifs
      · exact measurable_const
      · exact ThU_meas b ε hor d J u
    exact this.comp measurable_fst
  have g0 : 0 ≤ D.g := (FH.HX.g_pos hD).le
  by_cases hc : cfg b ε hor d J a.1 θ.1
  swap
  · have : ((FH.R6.famC (F0B b ε P hor d J κ g)).lab a).f ω G θ s y = 0 := if_neg hc
    rw [this, mul_zero, norm_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have fe : ((FH.R6.famC (F0B b ε P hor d J κ g)).lab a).f ω G θ s y = f0 b ε P hor d J κ a.1 ω.1 θ.1 y := if_pos hc
  by_cases hz : f0 b ε P hor d J κ a.1 ω.1 θ.1 y = 0
  · rw [fe, hz, mul_zero, norm_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hn : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0 := fun k e => hz (by
    unfold f0 swF; rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp)
  rw [fe]
  refine (f0U_le b ε P hor d J hD.τpos g0 hε hu ω.1 θ.1 (y := y) hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ))) ENNReal.toReal_nonneg)
  refine le_trans ?_ (FH.R6.heads_le hD b ε hor a.1 θ.1 (orient θ).2 hc hn)
  show (((((mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J a.1).filter fun z => z.head = true).card : ℕ) : ℝ) ≤ _
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
open FH.HX.Pm (E) in
/-- the trace side: `Tr exp(τJ (Gen + u S^tot)) = (Tr e^{-β(H_μ - uS)})²` -/
theorem trU {D : Local} (hD : D.Good) (ε μ : ℝ) (hor : Bool) (L J : ℕ) [NeZero L] [NeZero J] (h4 : 4 ≤ L) (u : ℝ) :
    (E (((D.τ * J : ℝ) : ℂ) • (Gen D ε μ (FHG.tor L) (FH.HY.ys 0 hor) 0 + (u:ℂ) • two (FH.P.spS (FHG.tor L).V)))).trace = (((pf (D.τ * J) (Hmu D L ε μ - (u:ℂ) • Sop L)) ^ 2 : ℝ) : ℂ) := by
  cases L with
  | zero => omega
  | succ n =>
  set β : ℝ := D.τ * J with hβ
  set K : FOp (n+1) := Hmu D (n+1) ε μ - (u:ℂ) • Sop (n+1) with hK
  have hS : Herm (Sop (n+1)) := by
    unfold Herm Sop; rw [diagonal_conjTranspose]; congr 1; funext s; exact Complex.conj_ofReal _
  have kH : Herm K := by
    have h1 := Hmu_herm D (n+1) ε μ
    unfold Herm at *; rw [hK, conjTranspose_sub, conjTranspose_smul, h1, hS, Complex.star_def, Complex.conj_ofReal]
  have t2 : Herm (two K) := by
    unfold Herm two l1 l2; rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, kH]
  rw [← FH.HX.Pe.pf_two kH β, ← trace_gexp t2, FH.HX.Pm.gexp_exp t2]
  have k : FH.P.KP D ε μ (FHG.tor (n+1)) (FH.HY.ys 0 hor) 0 = -(Hmu D (n+1) ε μ) := FH.HY.KP_tor D ε μ 0 hor n (by omega)
  have sp : (FH.P.spS (FHG.tor (n+1)).V : FOp (n+1)) = Sop (n+1) := rfl
  have e : Gen D ε μ (FHG.tor (n+1)) (FH.HY.ys 0 hor) 0 + (u:ℂ) • two (FH.P.spS (FHG.tor (n+1)).V) = -two K := by
    unfold Gen
    have s0 : ((FH.HY.ys 0 hor).s : ℂ) = 0 := by show ((0:ℝ):ℂ) = 0; simp
    rw [k, s0, zero_smul, add_zero]
    show two (-(Hmu D (n+1) ε μ)) + (u:ℂ) • two (Sop (n+1)) = -two K
    rw [hK]; unfold two l1 l2; ext a c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, kroneckerMap_apply, smul_eq_mul]; ring
  rw [e]
  show (E ((β:ℂ) • -two K)).trace = _
  congr 2
  ext a c; simp
/-- **Lemma A.11 with (A20) in the spin field: `FH.HY.A11`** -/
theorem A11_of {D : Local} (hD : D.Good) (b : SBas D) : FH.HY.A11 D b := by
  intro ε hε P hP hμ κ hκ L J nL nJ ev h4 hor u hu
  refine ⟨Tf b ε P hor L J κ 0 u, spinFac_of hD b hε P hor L J hκ 0 hu, ?_⟩
  have h1 := zrepU b ε P hor L J hD (fun κ => A25S_of b hD hε P hor L J h4 κ) κ 0 u (FH.W.cx (FH.HY.ys 0 hor))
  have h2 := A7U b ε P hor L J hD hε ev h4 hP le_rfl u (FH.HY.ys 0 hor) rfl (by show |(0:ℝ)| ≤ 1 / 2; norm_num)
  have c0 : FH.W.cx (FH.HY.ys 0 hor) = 0 := by rw [FH.HY.ys_cx]; exact_mod_cast FH.HY.e3_zero
  have v0 : (FH.HY.ys 0 hor).v = 0 := rfl
  rw [v0, zero_mul, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, trU hD ε P.μ hor L J h4 u] at h2
  rw [c0] at h1 h2
  have c : FH.HY.mulF (FH.R6.famC (F0B b ε P hor L J κ 0)) (Tf b ε P hor L J κ 0 u) = FH.R6.famC (FH.HY.mulF (F0B b ε P hor L J κ 0) (Tf b ε P hor L J κ 0 u)) := rfl
  rw [c, FH.R6.zrepC]; exact h1.trans h2
open FHGR.U FHGR.U.W FH.R6 FH.HY in
open FH.PB hiding stB prefTB prefB in
/-- **`S14x` for the definite prefix, without `A11`** -/
theorem S14x_all : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : FHG.Fix3 → FHG.Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → TopBr D b cst rk t5 → ∀ Clow > 0, LCin rk (FH.P.modelP D (FH.R6.prefB D b cst)) Clow → FH.HX.Pe.S14x rk D (FH.P.modelP D (FH.R6.prefB D b cst)) := by
  obtain ⟨Cf, H⟩ := FH.HY.S14x_of
  exact ⟨Cf, fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 Clow hC hl => H hD h1 hLC h4 h5 (A11_of hD b) Clow hC hl⟩
end FH.PH
#print axioms FH.PH.A11_of
#print axioms FH.PH.S14x_all
