/-
FH.W18_Term. The proof of `PC.A10S_of` for an ARBITRARY integrand `H (ω₁,…,ω_n) γ` in place of the scalar density of the path model:
the density of `π_Z` cancels the factors of `f_Z`, the bit and the filter of the marks disappear (`term_gen`), and the footprints
with `Γ_Z = 0` contribute nothing (`lists_gen`). No measurability of `H` is used. No axioms, no `sorry`.
-/
import FH.PC_A10
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FH.PC
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.W18
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
/-- the integral over the histories of one family of configurations -/
def famF (g : ℝ) (y : C.Fld) {n : ℕ} (H : (Fin n → (𝐘).Ω) → HB d J → ℂ) (ω : Fin n → (𝐘).Ω) : ℂ :=
  (∏ i, swF b ε P hor d J y (ω i)) * ∫ γ : HB d J, (∏ i, (if veto b ε hor d J γ.1 (ω i) then 1 else 0)) * H ω γ
    ∂muB P J g (Finset.univ.biUnion fun i => mkB b ε hor d J (ω i, false))
/-- the same with the coefficients of the labels -/
def FintH (κ g : ℝ) (y : C.Fld) {n : ℕ} (H : (Fin n → (𝐘).Ω) → HB d J → ℂ) (Z : Fin n → Finset (Sl d × Fin J)) (ω : Fin n → (𝐘).Ω) : ℂ :=
  ∫ ω₀ : HB d J, (∏ i, (if cfg b ε hor d J (Z i) (ω i) then f0 b ε P hor d J κ (Z i) ω₀.1 (ω i) y else 0)) * H ω ω₀ ∂muB P J g (Finset.univ.biUnion fun i => mkB b ε hor d J (ω i, false))
/-- one list -/
theorem term_gen (hτ : 0 < D.τ) (κ g : ℝ) (y : C.Fld) {n : ℕ} (H : (Fin n → (𝐘).Ω) → HB d J → ℂ) (Z : Fin n → (F0B b ε P hor d J κ g).ι) :
    (∫ θ, ∫ ω : HB d J, (∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω.1 (θ i).1.1 y else 0)) * H (fun i => (θ i).1.1) ω
        ∂muB P J g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) ∂Measure.pi fun i => ((F0B b ε P hor d J κ g).lab (Z i)).π) =
    ∫ ω, famF b ε P hor d J g y H ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 := by
  haveI := half_prob
  haveI pr : ∀ i, IsProbabilityMeasure (piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1) := fun i => ⟨piZ_prob (Z i).2.2.2.1 (Z i).2.2.2.2⟩
  -- (1) the integrand reads the configurations only
  have s1 : ∀ θ : ∀ i, ((F0B b ε P hor d J κ g).lab (Z i)).Θ, (∫ ω : HB d J, (∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω.1 (θ i).1.1 y else 0)) * H (fun i => (θ i).1.1) ω
        ∂muB P J g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1)) = FintH b ε P hor d J κ g y H (fun i => (Z i).1) fun i => (θ i).1.1 := fun θ => by
    unfold FintH
    by_cases c : ∀ i, cfg b ε hor d J (Z i).1 (θ i).1.1
    · have : muB P J g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) = muB P J g (Finset.univ.biUnion fun i => mkB b ε hor d J ((θ i).1.1, false)) := by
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
      have z1 : ∀ m : Measure (HB d J), ∫ ω₀, (∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω₀.1 (θ i).1.1 y else 0)) * H (fun i => (θ i).1.1) ω₀ ∂m = 0 := fun m => by simp only [z, zero_mul, integral_zero]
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
  have s2 := mp.integral_comp (MeasurableEquiv.piCongrRight e).measurableEmbedding fun x : Fin n → (𝐘).Ω × Bool => FintH b ε P hor d J κ g y H (fun i => (Z i).1) fun i => (x i).1
  refine s2.trans ?_
  rw [pi_fst]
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
  rw [Complex.real_smul, ENNReal.toReal_prod, Complex.ofReal_prod]; unfold FintH famF
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => ?_)
  show (∏ i, ((rhoZ b ε P hor d J κ (Z i).1 (ω i)).toReal : ℂ)) * ((∏ i, (if cfg b ε hor d J (Z i).1 (ω i) then f0 b ε P hor d J κ (Z i).1 ω₀.1 (ω i) y else 0)) * H ω ω₀) = (∏ i, swF b ε P hor d J y (ω i)) * ((∏ i, (if veto b ε hor d J ω₀.1 (ω i) then 1 else 0)) * H ω ω₀)
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (hω i)]; exact cancel b ε P hor d J hτ (Z i).2.2.2.1 (Z i).2.2.2.2 ω₀.1 (ω i) y
/-- all lists of length n -/
theorem lists_gen (hτ : 0 < D.τ) (κ g : ℝ) (h25 : A25S b ε P hor d J κ) (y : C.Fld) {n : ℕ} (H : (Fin n → (𝐘).Ω) → HB d J → ℂ) :
    (∑' Z : Fin n → (F0B b ε P hor d J κ g).ι, if Pairwise fun i j => Disjoint ((F0B b ε P hor d J κ g).lab (Z i)).S ((F0B b ε P hor d J κ g).lab (Z j)).S then
      ∫ θ, ∫ ω : HB d J, (∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω.1 (θ i).1.1 y else 0)) * H (fun i => (θ i).1.1) ω
        ∂muB P J g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) ∂Measure.pi fun i => ((F0B b ε P hor d J κ g).lab (Z i)).π else 0) =
    ∑' Z : Fin n → CZ d J, if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
      ∫ ω, famF b ε P hor d J g y H ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 else 0 := by
  let ι := (F0B b ε P hor d J κ g).ι
  let f : ι → CZ d J := fun Z => ⟨Z.1, Z.2.2.1⟩
  let φ : (Fin n → ι) → Fin n → CZ d J := fun Z i => f (Z i)
  have hφ : Function.Injective φ := fun Z Z' h => funext fun i => Subtype.ext (congrArg (fun q : CZ d J => q.1) (congrFun h i))
  refine Eq.trans ?_ (hφ.tsum_eq (f := fun Z : Fin n → CZ d J => if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
    ∫ ω, famF b ε P hor d J g y H ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 else 0) fun Z hZ => ?_)
  · refine tsum_congr fun Z => ?_
    have e : (Pairwise fun i j => Disjoint ((F0B b ε P hor d J κ g).lab (Z i)).S ((F0B b ε P hor d J κ g).lab (Z j)).S) ↔ Pairwise fun i j => Apart d J (φ Z i).1 (φ Z j).1 :=
      forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => SZr_disj d J _ _
    by_cases c : Pairwise fun i j => Apart d J (φ Z i).1 (φ Z j).1
    · refine (if_pos (e.2 c)).trans (Eq.trans ?_ (if_pos c).symm); exact term_gen b ε P hor d J hτ κ g y H Z
    · exact (if_neg fun h => c (e.1 h)).trans (if_neg c).symm
  · by_contra hr
    apply hZ; dsimp only
    have : ∃ i, GZ b ε P hor d J κ (Z i).1 = 0 := by
      by_contra c; push_neg at c
      exact hr ⟨fun i => ⟨(Z i).1, (Z i).2.1, (Z i).2, c i, h25 _⟩, rfl⟩
    obtain ⟨i, hi⟩ := this
    split_ifs
    · refine integral_eq_zero_of_ae ?_
      have := (Measure.quasiMeasurePreserving_eval (μ := fun i => refZ b ε hor d J (Z i).1) i).ae (sw_null b ε P hor d J hτ κ _ hi y)
      filter_upwards [this] with ω hω
      unfold famF
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hω, zero_mul]; rfl
    · rfl
end FH.W18
#print axioms FH.W18.term_gen
#print axioms FH.W18.lists_gen
