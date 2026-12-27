/-
FH.PF_Map: changes of the auxiliary variables in a term of (C5): dummies carry no variables (`Te_dum`); a cluster is the family of its members (`Te_flt`, `clu_eq`); the series of `e^{-V}` inside a term (`Te_exp`). No axioms, no `sorry`.
-/
import FH.PF_Cal
import FH.PF_Exp
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.R5 FH.R6 Classical
/-! ## measure preserving maps -/
section mp
variable {I : Type} [Fintype I]
/-- pairs of families, families of pairs -/
def prPi (A B : I → Type) [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] : ((∀ i, A i) × ∀ i, B i) ≃ᵐ ∀ i, A i × B i where
  toFun p i := (p.1 i, p.2 i)
  invFun q := (fun i => (q i).1, fun i => (q i).2)
  left_inv p := rfl
  right_inv q := rfl
  measurable_toFun := measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
theorem prPi_mp {A B : I → Type} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (prPi A B) ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  refine ⟨(prPi A B).measurable, (Measure.pi_eq_generateFrom (μ := fun i => (μ i).prod (ν i)) (C := fun i => Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) (fun i => generateFrom_prod) (fun i => isPiSystem_prod)
    (fun i => ⟨fun _ => Set.univ, fun _ => ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩) fun s hs => ?_).symm⟩
  choose a ha b hb e using hs
  have : (prPi A B) ⁻¹' (Set.univ.pi s) = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext p; simp only [← e, Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, true_implies]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [(prPi A B).map_apply, this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← e i, Measure.prod_prod]
/-- a family over a disjoint union -/
def sgPi {J : I → Type} (X : (s : Σ i, J i) → Type) [∀ s, MeasurableSpace (X s)] : (∀ i, ∀ j, X ⟨i, j⟩) ≃ᵐ ∀ s, X s where
  toFun p s := p s.1 s.2
  invFun q i j := q ⟨i, j⟩
  left_inv p := rfl
  right_inv q := rfl
  measurable_toFun := measurable_pi_lambda _ fun s => (measurable_pi_apply s.2).comp (measurable_pi_apply s.1)
  measurable_invFun := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply (⟨i, j⟩ : Σ i, J i)
theorem sgPi_mp {J : I → Type} [∀ i, Fintype (J i)] {X : (s : Σ i, J i) → Type} [∀ s, MeasurableSpace (X s)] (μ : ∀ s, Measure (X s)) [∀ s, SigmaFinite (μ s)] :
    MeasurePreserving (sgPi X) (Measure.pi fun i => Measure.pi fun j => μ ⟨i, j⟩) (Measure.pi μ) := by
  refine ⟨(sgPi X).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have : (sgPi X) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun j => s ⟨i, j⟩ := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h s => h s.1 s.2⟩
  rw [(sgPi X).map_apply, this, Measure.pi_pi]; simp only [Measure.pi_pi]
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
/-- a factor with one point -/
def fsU (A B : Type) [MeasurableSpace A] [MeasurableSpace B] [Unique B] : A × B ≃ᵐ A where
  toFun := Prod.fst
  invFun a := (a, default)
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv a := rfl
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk measurable_const
end mp
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {E : M.Hist → ML M → ℂ} {y : Fld}
/-! ## dummies -/
section dum
variable {I J : Type} [Fintype I] [Fintype J]
/-- labels without auxiliary variables and without marks -/
theorem Te_dum (L : I → Label M g) (D : J → Label M g) (hL : ∀ i, IsProbabilityMeasure (L i).π) (hD : ∀ j, IsProbabilityMeasure (D j).π) [∀ j, Unique (D j).Θ] (hm : ∀ j θ, (D j).marks θ = ∅) :
    Te (Sum.elim L D) E y = Te L (fun ω G => E ω G * ∏ j, (D j).f ω G (default : (D j).Θ).1 (default : (D j).Θ).2 y) y := by
  haveI h0 : ∀ s, IsProbabilityMeasure ((Sum.elim L D s).π) := fun s => by cases s; exacts [hL _, hD _]
  haveI : ∀ j, IsProbabilityMeasure ((Sum.elim L D (.inr j)).π) := hD
  haveI : Unique (∀ j, (Sum.elim L D (.inr j)).Θ) := (inferInstance : Unique (∀ j, (D j).Θ))
  let e := (MeasurableEquiv.sumPiEquivProdPi fun s => (Sum.elim L D s).Θ).trans (fsU (∀ i, (L i).Θ) (∀ j, (Sum.elim L D (.inr j)).Θ))
  have he : MeasurePreserving e (piM (Sum.elim L D)) (piM L) := (measurePreserving_sumPiEquivProdPi fun s => (Sum.elim L D s).π).trans measurePreserving_fst
  unfold Te
  rw [← he.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have u : unM (Sum.elim L D) θ = unM L (e θ) := by
    unfold unM; ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i | j, h⟩
      · exact ⟨i, h⟩
      · have : (D j).marks (θ (.inr j)).1 = ∅ := hm _ _
        rw [show (Sum.elim L D (.inr j)).marks (θ (.inr j)).1 = ∅ from this] at h; exact absurd h (Finset.notMem_empty _)
    · rintro ⟨i, h⟩; exact ⟨.inl i, h⟩
  show inn (Sum.elim L D) E y θ = inn L _ y (e θ)
  unfold inn; rw [u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Fintype.prod_sum_type, mul_assoc, mul_comm (∏ i, _)]
  congr 2
  exact Finset.prod_congr rfl fun j _ => by
    have : θ (.inr j) = (default : (D j).Θ) := Subsingleton.elim (α := (D j).Θ) _ _
    show (D j).f ω _ (θ (.inr j)).1 (θ (.inr j)).2 y = _
    rw [this]
end dum
/-! ## clusters -/
section clus
variable {I : Type} [Fintype I]
/-- `D` is the family `P` as one label, with a factor `c` -/
structure Fam1 {J : Type} [Fintype J] (y : Fld) (D : Label M g) (P : J → Label M g) (c : ℂ) where
  e : D.Θ ≃ᵐ ∀ j, (P j).Θ
  mp : MeasurePreserving e D.π (piM P)
  marks : ∀ θ, D.marks θ.1 = unM P (e θ)
  f : ∀ ω G θ, D.f ω G θ.1 θ.2 y = c * ∏ j, (P j).f ω G (e θ j).1 (e θ j).2 y
theorem Te_flt {J : I → Type} [∀ i, Fintype (J i)] {D : I → Label M g} {P : (Σ i, J i) → Label M g} {c : I → ℂ} (h : ∀ i, Fam1 y (D i) (fun j => P ⟨i, j⟩) (c i)) (hP : ∀ s, IsProbabilityMeasure (P s).π) :
    Te D E y = (∏ i, c i) * Te P E y := by
  let e := (MeasurableEquiv.piCongrRight fun i => (h i).e).trans (sgPi fun s => (P s).Θ)
  haveI : ∀ i, SigmaFinite (D i).π := fun i => by
    haveI : IsProbabilityMeasure (D i).π := by
      have := (h i).mp.symm.map_eq
      rw [← this]; exact Measure.isProbabilityMeasure_map (h i).e.symm.measurable.aemeasurable
    infer_instance
  have he : MeasurePreserving e (piM D) (piM P) := (measurePreserving_pi _ _ fun i => (h i).mp).trans (sgPi_mp fun s => (P s).π)
  refine Te_map e he _ fun θ => ?_
  have ap : ∀ i j, e θ ⟨i, j⟩ = (h i).e (θ i) j := fun _ _ => rfl
  have u : unM D θ = unM P (e θ) := by
    unfold unM; ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, (h _).marks, unM]
    exact ⟨fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩, fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩⟩
  unfold inn; rw [← integral_const_mul, u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  simp only [(h _).f]
  rw [Finset.prod_mul_distrib, ← Finset.univ_sigma_univ, Finset.prod_sigma]
  simp only [ap]; ring
/-- a singleton -/
def one1 (D P : Label M g) (h : D = { P with S := D.S }) (hP : IsProbabilityMeasure P.π) : Fam1 y D (fun _ : Fin 1 => P) 1 := by
  rw [h]
  exact {
    e := (MeasurableEquiv.piUnique fun _ : Fin 1 => P.Θ).symm
    mp := (measurePreserving_piUnique fun _ : Fin 1 => P.π).symm
    marks := fun θ => by unfold unM; ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
    f := fun ω G θ => by rw [Fin.prod_univ_one, one_mul]; rfl }
/-- the cluster of FH.C_Defs -/
def clu1 {U : Pot M} {F : Fam M g} {R : ℝ} {W : ℕ} {c₀ : ℝ} (c : CIx F R W) (hP : ∀ i, IsProbabilityMeasure (((c.1.2 i).asLabel U F R W c₀).π₀)) (hs : ∀ i k, IsProbabilityMeasure (M.trLaw (((c.1.2 i).asLabel U F R W c₀).x k) (((c.1.2 i).asLabel U F R W c₀).r k) (M.nT g (((c.1.2 i).asLabel U F R W c₀).r k)))) :
    Fam1 y (cluster U F R W c₀ c) (fun i => (c.1.2 i).asLabel U F R W c₀) ((c.1.1.factorial : ℂ)⁻¹) :=
  let P : Fin c.1.1 → Label M g := fun i => (c.1.2 i).asLabel U F R W c₀
  let X : (Σ i, (P i).nF) → Type := fun s => Tr M (M.nT g ((P s.1).r s.2))
  let ν : ∀ s, Measure (X s) := fun s => M.trLaw ((P s.1).x s.2) ((P s.1).r s.2) _
  haveI : ∀ i, IsProbabilityMeasure (P i).π₀ := hP
  haveI hν : ∀ s, IsProbabilityMeasure (ν s) := fun s => hs s.1 s.2
  haveI : ∀ i, IsProbabilityMeasure (Measure.pi fun k => ν ⟨i, k⟩) := fun i => inferInstance
  haveI : IsProbabilityMeasure (cluster U F R W c₀ c).π₀ := (inferInstance : IsProbabilityMeasure (Measure.pi fun i => (P i).π₀))
  haveI : SigmaFinite (Measure.pi ν) := inferInstance
  { e := (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (∀ i, (P i).Θ₀)) (sgPi X).symm).trans (prPi (fun i => (P i).Θ₀) fun i => ∀ k, X ⟨i, k⟩)
    mp := ((MeasurePreserving.id _).prod (sgPi_mp ν).symm).trans (prPi_mp (fun i => (P i).π₀) fun i => Measure.pi fun k => ν ⟨i, k⟩)
    marks := fun θ => rfl
    f := fun ω G θ => rfl }
end clus
/-! ## the exponential series -/
section expo
variable {I : Type} [Fintype I] {L : I → Label M g} {K : ℝ≥0} (ev : Ev M mG g) (hE : EO mG g E K) (hL : ∀ i, LO mG agree y (L i))
omit [Fintype I] in
include ev hE in
theorem EO.mul {f : M.Hist → ML M → ℂ} {b : ℝ≥0} (mf : Measurable fun p : M.Hist × ML M => f p.1 p.2) (hf : ∀ ω G, ‖f ω G‖ ≤ b) : EO mG g (fun ω G => E ω G * f ω G) (K * b) := by
  refine ⟨hE.meas.mul mf, fun G => ?_⟩
  calc _ ≤ ∫⁻ ω, ‖E ω G‖ₑ * b ∂M.mu g G := lintegral_mono fun ω => by
        rw [enorm_mul]; exact mul_le_mul_left' (by rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hf ω G)) _
    _ = (∫⁻ ω, ‖E ω G‖ₑ ∂M.mu g G) * b := lintegral_mul_const' _ _ ENNReal.coe_ne_top
    _ ≤ _ := by push_cast; exact mul_le_mul_right' (hE.bd G) _
include ev hE hL in
/-- **`e^{∑ v}` may be expanded inside a term** -/
theorem Te_exp {B : Type} [Countable B] {v : B → M.Hist → ML M → ℂ} {d : B → ℝ≥0} (mv : ∀ b, Measurable fun p : M.Hist × ML M => v b p.1 p.2) (hv : ∀ b ω G, ‖v b ω G‖ ≤ d b) (sd : Summable d) :
    Te L (fun ω G => E ω G * Complex.exp (∑' b, v b ω G)) y = ∑' x : Ls B, ((wf x.1 : ℝ) : ℂ) * Te L (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) y := by
  have sv : ∀ ω G, Summable fun b => ‖v b ω G‖ := fun ω G => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => hv b ω G) (NNReal.summable_coe.2 sd)
  let D : Ls B → ℝ := fun x => (wf x.1 : ℝ) * ∏ l, (d (x.2 l) : ℝ)
  have sD : Summable D := by
    have := ls_fin (a := fun b => (d b : ℝ≥0∞)) (ENNReal.tsum_coe_ne_top_iff_summable.2 sd)
    have e : ∀ x : Ls B, (wf x.1 : ℝ≥0∞) * ∏ i, (d (x.2 i) : ℝ≥0∞) = ((wf x.1 * ∏ i, d (x.2 i) : ℝ≥0) : ℝ≥0∞) := fun x => by push_cast; rfl
    rw [tsum_congr e, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at this
    exact this.congr fun x => by simp only [D]; push_cast; rfl
  have hx : ∀ x : Ls B, EO mG g (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) (K * ∏ l, d (x.2 l)) := fun x => EO.mul ev hE (Finset.measurable_prod _ fun l _ => mv _) fun ω G => by
    rw [norm_prod]; push_cast; exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => hv _ _ _
  haveI := pr_L hL
  have w0 : ∀ x : Ls B, ‖((wf x.1 : ℝ) : ℂ)‖ = wf x.1 := fun x => (Complex.norm_real _).trans (Real.norm_of_nonneg (wf x.1).2)
  set A := ∏ i, (L i).A
  have A0 : 0 ≤ A := prA0 hL
  have ar : ∀ (T : ℝ) (x : Ls B), (wf x.1 : ℝ) * (((K * ∏ l, d (x.2 l) : ℝ≥0) : ℝ) * T) = K * T * D x := fun T x => by
    have : ((K * ∏ l, d (x.2 l) : ℝ≥0) : ℝ) = K * ∏ l, (d (x.2 l) : ℝ) := by push_cast; rfl
    rw [this]; simp only [D]
    generalize ∏ l, (d (x.2 l) : ℝ) = q
    ring
  -- inside
  have s1 : ∀ᵐ θ ∂piM L, inn L (fun ω G => E ω G * Complex.exp (∑' b, v b ω G)) y θ = ∑' x : Ls B, ((wf x.1 : ℝ) : ℂ) * inn L (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) y θ := by
    filter_upwards [ae_all_iff.2 fun x : Ls B => in_ae ev (hx x) hL] with θ h
    let Fx : Ls B → M.Hist → ℂ := fun x ω => ((wf x.1 : ℝ) : ℂ) * (E ω (unM L θ) * (∏ l, v (x.2 l) ω (unM L θ)) * ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y)
    have i1 : ∀ x, Integrable (Fx x) (M.mu g (unM L θ)) := fun x => (h x).1.const_mul _
    have i2 : Summable fun x => ∫ ω, ‖Fx x ω‖ ∂M.mu g (unM L θ) := by
      refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun _ => norm_nonneg _) (fun x => ?_) (sD.mul_left (K * A))
      simp only [Fx, norm_mul (((wf _ : ℝ)) : ℂ), w0]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (h x).2.2 (wf x.1).2).trans (le_of_eq (ar _ x))
    have := (hasSum_integral_of_summable_integral_norm i1 i2).tsum_eq
    have e1 : ∀ x, ∫ ω, Fx x ω ∂M.mu g (unM L θ) = ((wf x.1 : ℝ) : ℂ) * inn L (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) y θ := fun x => integral_const_mul _ _
    simp only [e1] at this
    rw [this]; unfold inn
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [← (exp_ls (sv ω (unM L θ))).tsum_eq, ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun x => by simp only [Fx]; ring
  unfold Te
  rw [integral_congr_ae s1]
  have j1 : ∀ x : Ls B, Integrable (fun θ => ((wf x.1 : ℝ) : ℂ) * inn L (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) y θ) (piM L) := fun x => (in_int ev (hx x) hL).const_mul _
  have j2 : Summable fun x : Ls B => ∫ θ, ‖((wf x.1 : ℝ) : ℂ) * inn L (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) y θ‖ ∂piM L := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun _ => norm_nonneg _) (fun x => ?_) (sD.mul_left (K * A))
    simp only [norm_mul (((wf _ : ℝ)) : ℂ), w0]
    rw [integral_const_mul]
    have b : ∫ θ, ‖inn L (fun ω G => E ω G * ∏ l, v (x.2 l) ω G) y θ‖ ∂piM L ≤ (K * ∏ l, d (x.2 l) : ℝ≥0) * A := by
      refine (integral_mono_ae (in_int ev (hx x) hL).norm (integrable_const _) ((in_ae ev (hx x) hL).mono fun θ h => h.2.1)).trans (le_of_eq ?_)
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    refine (mul_le_mul_of_nonneg_left b (wf x.1).2).trans (le_of_eq (ar _ x))
  rw [← (hasSum_integral_of_summable_integral_norm j1 j2).tsum_eq]
  exact tsum_congr fun x => integral_const_mul _ _
end expo
end FH.PF
#print axioms FH.PF.Te_dum
#print axioms FH.PF.Te_flt
#print axioms FH.PF.clu1
#print axioms FH.PF.one1
#print axioms FH.PF.Te_exp
