/-
FH.PD_Ref: **(a), second part: the Duhamel series about the ordinary evolution as ONE integral over the reference measure of marked data** (`Sys.ref` of FH.AR_Marked), for any system of letters `Mf l`, supported in `X l`, with absolutely convergent sum.
`trace_ref`: `Tr e^{t(A + Σ_l Mf_l)} = ∫ (Σ_{α : failed labels of α = η₀} ch V (letters with prescribed labels) α α) d ref`, and the integrand is integrable. The insertion of the site basis at every vertex is `MvF`. No axioms, no `sorry`.
-/
import FH.PD_Dys
import FH.PA_Vac
open MeasureTheory Matrix FH.AR
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section sig
variable {ι : Type} [Countable ι] {β : ι → Type} [∀ i, MeasurableSpace (β i)]
lemma sig_meas {γ : Type*} [MeasurableSpace γ] {f : (Σ i, β i) → γ} (h : ∀ i, Measurable fun x => f ⟨i, x⟩) : Measurable f := by
  intro s hs; exact MeasurableSpace.measurableSet_iInf.2 fun i => h i hs
/-- integral over a sum of images -/
theorem sig_int (ν : ∀ i, Measure (β i)) {f : (Σ i, β i) → ℂ} (hm : ∀ i, Measurable fun x => f ⟨i, x⟩) (hi : ∀ i, Integrable (fun x => f ⟨i, x⟩) (ν i))
    (hs : Summable fun i => ∫ x, ‖f ⟨i, x⟩‖ ∂ν i) : Integrable f (Measure.sum fun i => (ν i).map (Sigma.mk i)) ∧
    HasSum (fun i => ∫ x, f ⟨i, x⟩ ∂ν i) (∫ p, f p ∂Measure.sum fun i => (ν i).map (Sigma.mk i)) := by
  have me := fun i => (FH.PA.emb_mk (β := β) i)
  have h : Integrable f (Measure.sum fun i => (ν i).map (Sigma.mk i)) := by
    refine ⟨(sig_meas hm).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_sum_measure]
    have e : ∀ i, ∫⁻ p, ‖f p‖ₑ ∂(ν i).map (Sigma.mk i) = ENNReal.ofReal (∫ x, ‖f ⟨i, x⟩‖ ∂ν i) := fun i => by
      rw [(me i).lintegral_map, ofReal_integral_norm_eq_lintegral_enorm (hi i)]
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]; exact ENNReal.ofReal_lt_top
  refine ⟨h, ?_⟩
  have := hasSum_integral_measure h
  exact this.congr_fun fun i => ((me i).integral_map _).symm
end sig
section ref
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
/-- the letter `v.1` between the input labels `v.2.1` and the output labels `v.2.2` on `X`; both are `e` off `X` -/
def MvF (Mf : Y.ι → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) (v : Y.V) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := fun β α => open Classical in
  if (∀ x, x ∉ Y.X v.1 → v.2.1 x = Y.e ∧ v.2.2 x = Y.e) ∧ (∀ x ∈ Y.X v.1, α x = v.2.1 x ∧ β x = v.2.2 x) ∧ ∀ x, x ∉ Y.X v.1 → β x = α x then Mf v.1 β α else 0
variable {Mf : Y.ι → Matrix (S → Y.Λ) (S → Y.Λ) ℂ}
/-- exactly one pair of labels -/
lemma MvF_one (h0 : ∀ l β α, Mf l β α ≠ 0 → ∀ x, x ∉ Y.X l → β x = α x) (l : Y.ι) (β α : S → Y.Λ) (p : (S → Y.Λ) × (S → Y.Λ)) :
    MvF Mf (l, p) β α = open Classical in if p = (fun x => if x ∈ Y.X l then α x else Y.e, fun x => if x ∈ Y.X l then β x else Y.e) then Mf l β α else 0 := by
  classical
  unfold MvF
  by_cases h : Mf l β α = 0
  · simp [h]
  have k := h0 l β α h
  refine if_congr ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩ rfl rfl
  · refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> by_cases hx : x ∈ Y.X l
    · simp only [if_pos hx]; exact (h2 x hx).1.symm
    · simp only [if_neg hx]; exact (h1 x hx).1
    · simp only [if_pos hx]; exact (h2 x hx).2.symm
    · simp only [if_neg hx]; exact (h1 x hx).2
  · rintro rfl
    exact ⟨fun x hx => by simp only [if_neg hx, and_self], fun x hx => by simp only [if_pos hx, and_self], k⟩
/-- integrand: closed ordered products with the prescribed failed labels at time 0 -/
def Tw (V : ℝ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) (Mf : Y.ι → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) (t : ℝ) (ω : Y.Ω) : ℂ := open Classical in
  ∑ α : S → Y.Λ, if (fun x => mask (α x)) = ω.1.2.2 then ch V (MvF Mf) ω.1.1 ω.1.2.1 ω.2 t α α else 0
theorem trace_ref {A B X : Matrix (S → Y.Λ) (S → Y.Λ) ℂ} {V : ℝ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ} (hV : ∀ s : ℝ, FH.A.IsExp ((s:ℂ) • A) (V s))
    (h0 : ∀ l β α, Mf l β α ≠ 0 → ∀ x, x ∉ Y.X l → β x = α x) (hs : ∀ β α, Summable fun l => ‖Mf l β α‖) (hB : ∀ β α, HasSum (fun l => Mf l β α) (B β α))
    {t : ℝ} (ht : 0 ≤ t) (hX : FH.A.IsExp ((t:ℂ) • (A + B)) X) : Integrable (Tw V Mf t) (Y.ref t) ∧ ∫ ω, Tw V Mf t ω ∂Y.ref t = X.trace := by
  classical
  have e1 : ∀ β α (φ : ℂ → ℝ), φ 0 = 0 → ∀ l, HasSum (fun p => φ (MvF Mf (l, p) β α)) (φ (Mf l β α)) := fun β α φ h l => by
    have := hasSum_single (f := fun p => φ (MvF Mf (l, p) β α)) (fun x => if x ∈ Y.X l then α x else Y.e, fun x => if x ∈ Y.X l then β x else Y.e) fun p hp => by dsimp only; rw [MvF_one h0, if_neg hp, h]
    rwa [MvF_one h0, if_pos rfl] at this
  have s1 : ∀ β α, Summable fun v : Y.V => ‖MvF Mf v β α‖ := fun β α =>
    (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun l => (e1 β α norm norm_zero l).summable, (hs β α).congr fun l => ((e1 β α norm norm_zero l).tsum_eq).symm⟩
  have b1 : ∀ β α, HasSum (fun v : Y.V => MvF Mf v β α) (B β α) := fun β α => by
    have h := (s1 β α).of_norm.hasSum
    have h2 := h.prod_fiberwise fun l => by
      have := hasSum_single (f := fun p => MvF Mf (l, p) β α) (fun x => if x ∈ Y.X l then α x else Y.e, fun x => if x ∈ Y.X l then β x else Y.e) fun p hp => by dsimp only; rw [MvF_one h0, if_neg hp]
      rwa [MvF_one h0, if_pos rfl] at this
    rw [(hB β α).unique h2]; exact h
  have key := fun β α => dys_letters (M := MvF Mf) hV s1 b1 ht hX β α
  let em : Y.Disc ≃ (S → Option Y.Λ) × (Σ n : ℕ, Fin n → Y.V) := { toFun := fun c => (c.2.2, ⟨c.1, c.2.1⟩), invFun := fun c => ⟨c.2.1, c.2.2, c.1⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have cs : ∀ c : Y.Disc, Continuous fun u : Fin c.1 → ℝ => Tw V Mf t ⟨c, u⟩ := fun c => by
    unfold Tw; refine continuous_finset_sum _ fun α _ => ?_
    show Continuous fun u : Fin c.1 → ℝ => if (fun x => mask (α x)) = c.2.2 then ch V (MvF Mf) c.1 c.2.1 u t α α else 0
    split_ifs
    · exact (key α α).2.2 _ _
    · exact continuous_const
  have nb : Summable fun c : Y.Disc => ∫ u in Simp c.1 t, ‖Tw V Mf t ⟨c, u⟩‖ := by
    rw [← em.symm.summable_iff]
    have : Summable fun q : (S → Option Y.Λ) × (Σ n : ℕ, Fin n → Y.V) => ∑ α : S → Y.Λ, (if (fun x => mask (α x)) = q.1 then (1:ℝ) else 0) * ∫ u in Simp q.2.1 t, ‖ch V (MvF Mf) q.2.1 q.2.2 u t α α‖ :=
      summable_sum fun α _ => Summable.mul_of_nonneg (f := fun η : S → Option Y.Λ => if (fun x => mask (α x)) = η then (1:ℝ) else 0) (g := fun q : (Σ n : ℕ, Fin n → Y.V) => ∫ u in Simp q.1 t, ‖ch V (MvF Mf) q.1 q.2 u t α α‖)
        (Summable.of_finite) (key α α).2.1 (fun η => by positivity) fun q => integral_nonneg fun _ => norm_nonneg _
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun _ => norm_nonneg _) (fun q => ?_) this
    simp only [← integral_const_mul]
    rw [← integral_finset_sum _ fun α _ => (simp_intF ((key α α).2.2 q.2.1 q.2.2).norm).const_mul _]
    refine setIntegral_mono_on (simp_intF (cs (em.symm q)).norm) (integrable_finset_sum _ fun α _ => (simp_intF ((key α α).2.2 q.2.1 q.2.2).norm).const_mul _) (simp_meas _ _) fun u _ => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    show ‖(if (fun x => mask (α x)) = q.1 then ch V (MvF Mf) q.2.1 q.2.2 u t α α else 0)‖ ≤ _
    split_ifs <;> simp
  obtain ⟨h1, h2⟩ := sig_int (fun c : Y.Disc => (volume : Measure (Fin c.1 → ℝ)).restrict (Simp c.1 t)) (f := Tw V Mf t) (fun c => (cs c).measurable) (fun c => simp_intF (cs c)) nb
  refine ⟨h1, h2.unique ?_⟩
  have h3 : HasSum (fun q : (Σ n : ℕ, Fin n → Y.V) => ∑ α, ∫ u in Simp q.1 t, ch V (MvF Mf) q.1 q.2 u t α α) X.trace := hasSum_sum fun α _ => (key α α).1
  have h4 := h2.summable
  rw [← em.symm.hasSum_iff]
  have h5 := (em.symm.summable_iff.2 h4)
  have h6 := h5.hasSum
  have h7 : Summable fun q : (Σ n : ℕ, Fin n → Y.V) × (S → Option Y.Λ) => ∫ u in Simp q.1.1 t, Tw V Mf t ⟨⟨q.1.1, q.1.2, q.2⟩, u⟩ := (Equiv.prodComm _ _).summable_iff.2 h5
  have h8 : HasSum (fun q : (Σ n : ℕ, Fin n → Y.V) × (S → Option Y.Λ) => ∫ u in Simp q.1.1 t, Tw V Mf t ⟨⟨q.1.1, q.1.2, q.2⟩, u⟩) X.trace := by
    have k := h7.hasSum.prod_fiberwise fun q => hasSum_fintype _
    have : (fun q : (Σ n : ℕ, Fin n → Y.V) => ∑ η, ∫ u in Simp q.1 t, Tw V Mf t ⟨⟨q.1, q.2, η⟩, u⟩) = fun q => ∑ α, ∫ u in Simp q.1 t, ch V (MvF Mf) q.1 q.2 u t α α := by
      funext q
      rw [← integral_finset_sum _ fun η _ => simp_intF (cs ⟨q.1, q.2, η⟩), ← integral_finset_sum _ fun α _ => simp_intF ((key α α).2.2 q.1 q.2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show ∑ η, ∑ α : S → Y.Λ, (if (fun x => mask (α x)) = η then ch V (MvF Mf) q.1 q.2 u t α α else 0) = _
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ => by rw [Finset.sum_ite_eq]; simp
    rw [this] at k; rw [h3.unique k]; exact h7.hasSum
  exact (Equiv.prodComm _ _).hasSum_iff.1 h8
end ref
end FH.PD
#print axioms FH.PD.trace_ref
