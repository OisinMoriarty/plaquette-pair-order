/-
FH.AR_Event: "the passage from the operator exponential to the event expansion" (the working text.md l. 353-355), in finite dimension.
For a finite label set `K`, on-site energies `a : K → ℝ` and any complex matrix `B`:
  (e^{t(-diag a + B)})_{βα} = Σ_n ∫_{0<u_0<…<u_{n-1}<t} Σ_{paths γ, γ_0=α, γ_n=β} ∏ B(γ_{k+1},γ_k) e^{-∫a(γ)} du,
with absolutely convergent series. Consequences: nonnegative weights give nonnegative kernels. 
-/
import FH.AR_Dyson
import FH.A_Rot
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open MeasureTheory Filter Topology NormedSpace Matrix

section norm
variable {K : Type} [Fintype K] [DecidableEq K]
/-- matrices as operators -/
def toOp : Matrix K K ℂ ≃ₐ[ℂ] ((K → ℂ) →L[ℂ] (K → ℂ)) := Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (K → ℂ))
attribute [-instance] instTopologicalSpaceMatrix
/-- a Banach algebra norm on matrices (operator norm for the maximum norm); used locally only -/
@[reducible] def nrg : NormedRing (Matrix K K ℂ) :=
  NormedRing.induced (Matrix K K ℂ) ((K → ℂ) →L[ℂ] (K → ℂ)) (toOp (K := K)).toRingEquiv.toRingHom toOp.injective
attribute [local instance] nrg
@[reducible] def nal : NormedAlgebra ℂ (Matrix K K ℂ) :=
  { (inferInstance : Algebra ℂ (Matrix K K ℂ)) with
    norm_smul_le := fun c x => by
      show ‖toOp (c • x)‖ ≤ ‖c‖ * ‖toOp x‖
      rw [map_smul (toOp (K := K)) c x]; exact norm_smul_le c (toOp x) }
attribute [local instance] nal
@[reducible] def nalR : NormedAlgebra ℝ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix K K ℂ)
attribute [local instance] nalR
theorem cpl : @CompleteSpace (Matrix K K ℂ) (nrg (K := K)).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
  FiniteDimensional.complete ℂ (Matrix K K ℂ)
attribute [local instance] cpl

/-- entries are continuous -/
def ent (β α : K) : Matrix K K ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M β α, map_add' := fun _ _ => rfl, map_smul' := fun c M => by
        show ((c : ℂ) • M) β α = _ ; simp }
theorem ent_apply (β α : K) (M : Matrix K K ℂ) : ent β α M = M β α := rfl

/-- the kernel with exactly `n` events, by recursion on the last event -/
def dk (a : K → ℝ) (B : Matrix K K ℂ) : ℕ → ℝ → K → K → ℂ
  | 0, t, β, α => if β = α then (Real.exp (-t * a α) : ℂ) else 0
  | n+1, t, β, α => ∫ s in (0:ℝ)..t, ∑ γ, (Real.exp (-(t - s) * a β) : ℂ) * B β γ * dk a B n s γ α

theorem dk_succ (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) (t : ℝ) (β α : K) :
    dk a B (n+1) t β α = ∫ s in (0:ℝ)..t, ∑ γ, (Real.exp (-(t - s) * a β) : ℂ) * B β γ * dk a B n s γ α := rfl

theorem U_diag (a : K → ℝ) (t : ℝ) (β α : K) :
    U (-(diagonal fun k => (a k : ℂ))) t β α = if β = α then (Real.exp (-t * a α) : ℂ) else 0 := by
  -- both sides solve the same equation; easier: compare the series entrywise
  have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • (-(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ)))
  have h1 := h.mapL (ent β α)
  have e : (fun n : ℕ => ent β α ((expSeries ℝ (Matrix K K ℂ) n) fun _ => t • (-(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ)))
      = fun n : ℕ => if β = α then (((n.factorial : ℝ)⁻¹ * (-t * a α)^n : ℝ) : ℂ) else 0 := by
    funext n
    rw [expSeries_apply_eq]
    have e1 : (t • (-(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ)) = diagonal fun k => ((-t * a k : ℝ) : ℂ) := by
      ext i j
      show ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ)) i j = _
      by_cases hij : i = j <;> simp [hij, diagonal]
    rw [e1, diagonal_pow, ent_apply]
    show (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (diagonal ((fun k => ((-t * a k : ℝ) : ℂ))^n) β α) = _
    by_cases hij : β = α
    · subst hij; simp
    · simp [hij]
  rw [e] at h1
  refine h1.unique ?_
  by_cases hij : β = α
  · simp only [hij, if_true]
    have := NormedSpace.expSeries_div_hasSum_exp ℝ (-t * a α)
    rw [← Real.exp_eq_exp_ℝ] at this
    refine Complex.hasSum_ofReal.2 ?_
    convert this using 2; rw [div_eq_inv_mul]
  · simp only [hij, if_false]; exact hasSum_zero

theorem dk_eq (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) (t : ℝ) (β α : K) :
    dy (-(diagonal fun k => (a k : ℂ))) B n t β α = dk a B n t β α := by
  induction n generalizing t β α with
  | zero => exact U_diag a t β α
  | succ n ih =>
    show ent β α (∫ s in (0:ℝ)..t, _) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [ent_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun γ _ => by rw [ih s γ α]]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_eq_single β]
      · rw [U_diag, if_pos rfl]
      · intro k _ hk; rw [U_diag, if_neg (Ne.symm hk), zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact (((U_cont _).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (dy_cont _ _ n) |>.intervalIntegrable _ _

/-- **Event expansion, recursive form.** `E` is any value of the convergent matrix series `Σ S^n/n!` (`FH.A.IsExp`). -/
theorem event_rec (a : K → ℝ) (B : Matrix K K ℂ) {t : ℝ} (ht : 0 ≤ t) {E : Matrix K K ℂ}
    (hE : FH.A.IsExp ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) + B)) E) (β α : K) :
    HasSum (fun n => dk a B n t β α) (E β α) ∧ Summable fun n => ‖dk a B n t β α‖ := by
  set G := -(diagonal fun k => (a k : ℂ)) + B
  obtain ⟨h1, h2⟩ := dyson (-(diagonal fun k => (a k : ℂ))) B ht
  have hEe : E β α = (NormedSpace.exp ℝ (t • G)) β α := by
    have h3 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • G)).mapL (ent β α)
    have h4 : HasSum (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • ((t:ℂ) • G)^n) β α)) (E β α) :=
      Pi.hasSum.1 (Pi.hasSum.1 hE β) α
    refine h4.unique ?_
    convert h3 using 2 with n
    rw [expSeries_apply_eq, ent_apply]
    show _ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (((t:ℂ) • G)^n) β α
    simp
  rw [hEe]
  have h5 := h1.mapL (ent β α)
  simp only [ent_apply, dk_eq] at h5
  refine ⟨h5, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h2.mul_left ‖ent β α‖)⟩
  rw [← dk_eq, ← ent_apply β α (dy _ _ _ _)]; exact (ent β α).le_opNorm _

theorem dk_cont (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) (β α : K) : Continuous fun t => dk a B n t β α := by
  have := (ent β α).continuous.comp (dy_cont (-(diagonal fun k => (a k : ℂ))) B n)
  refine this.congr fun t => ?_
  exact dk_eq a B n t β α
end norm

/-! ## Explicit simplex form -/
variable {K : Type} [Fintype K] [DecidableEq K]

/-- `0 < u_0 < … < u_{n-1} < t` -/
def Simp (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := {u | (∀ i, 0 < u i ∧ u i < t) ∧ StrictMono u}

/-- weight of a path with states `γ_0,…,γ_n` and event times `u` -/
def wt (a : K → ℝ) (B : Matrix K K ℂ) : (n : ℕ) → (Fin n → ℝ) → (Fin (n+1) → K) → ℝ → ℂ
  | 0, _, γ, t => (Real.exp (-t * a (γ 0)) : ℂ)
  | n+1, u, γ, t => (Real.exp (-(t - u (Fin.last n)) * a (γ (Fin.last (n+1)))) : ℂ) * B (γ (Fin.last (n+1))) (γ (Fin.last n).castSucc)
      * wt a B n (Fin.init u) (Fin.init γ) (u (Fin.last n))

theorem wt_cont (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) (γ : Fin (n+1) → K) :
    Continuous fun p : (Fin n → ℝ) × ℝ => wt a B n p.1 γ p.2 := by
  induction n with
  | zero => unfold wt; fun_prop
  | succ n ih =>
    have h := (ih (Fin.init γ)).comp (f := fun p : (Fin (n+1) → ℝ) × ℝ => ((Fin.init p.1 : Fin n → ℝ), p.1 (Fin.last n)))
      (by refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
          · exact (continuous_apply i.castSucc).comp continuous_fst
          · exact (continuous_apply _).comp continuous_fst)
    unfold wt
    refine Continuous.mul (by fun_prop) h

theorem wt_c (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) (γ : Fin (n+1) → K) (t : ℝ) : Continuous fun u : Fin n → ℝ => wt a B n u γ t :=
  (wt_cont a B n γ).comp (f := fun u : Fin n → ℝ => (u, t)) (by fun_prop)
theorem wt_zero (a : K → ℝ) (B : Matrix K K ℂ) (u : Fin 0 → ℝ) (γ : Fin 1 → K) (t : ℝ) : wt a B 0 u γ t = (Real.exp (-t * a (γ 0)) : ℂ) := rfl
theorem wt_succ (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) (u : Fin (n+1) → ℝ) (γ : Fin (n+2) → K) (t : ℝ) : wt a B (n+1) u γ t =
    (Real.exp (-(t - u (Fin.last n)) * a (γ (Fin.last (n+1)))) : ℂ) * B (γ (Fin.last (n+1))) (γ (Fin.last n).castSucc)
      * wt a B n (Fin.init u) (Fin.init γ) (u (Fin.last n)) := rfl
attribute [irreducible] wt

theorem simp_meas (n : ℕ) (t : ℝ) : MeasurableSet (Simp n t) := by
  have : Simp n t = (⋂ i, {u | 0 < u i ∧ u i < t}) ∩ ⋂ i, ⋂ j, {u : Fin n → ℝ | i < j → u i < u j} := by
    ext u; simp [Simp, StrictMono]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
  · by_cases h : i < j
    · simp only [h, true_imp_iff]; exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]

theorem simp_int {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) : IntegrableOn f (Simp n t) := by
  have : IntegrableOn f (Set.pi Set.univ fun _ : Fin n => Set.Icc 0 t) :=
    hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  exact this.mono_set fun u hu i _ => ⟨(hu.1 i).1.le, (hu.1 i).2.le⟩

theorem snoc_simp {n : ℕ} {t s : ℝ} {u : Fin n → ℝ} :
    (Fin.snoc u s : Fin (n+1) → ℝ) ∈ Simp (n+1) t ↔ (0 < s ∧ s < t) ∧ u ∈ Simp n s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 (Fin.last n), fun i => ⟨by simpa using (h1 i.castSucc).1, ?_⟩, fun i j hij => ?_⟩
    · simpa using h2 (Fin.castSucc_lt_last i)
    · simpa using h2 (Fin.castSucc_lt_castSucc_iff.2 hij)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · refine Fin.lastCases (by simpa using h1) (fun i => ?_) i
      simpa using ⟨(h2 i).1, (h2 i).2.trans h1.2⟩
    · refine Fin.lastCases (fun h => absurd h (not_lt.2 (Fin.le_last _))) (fun i => ?_) i
      refine Fin.lastCases (fun _ => by simpa using (h2 i).2) (fun j h => ?_) j
      simpa using h3 (Fin.castSucc_lt_castSucc_iff.1 h)

/-- integral over the simplex, last time first -/
theorem simp_succ {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : (Fin (n+1) → ℝ) → ℂ} (hf : Continuous f) :
    ∫ u in Simp (n+1) t, f u = ∫ s in (0:ℝ)..t, ∫ u in Simp n s, f (Fin.snoc u s) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hsy : ∀ p : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm p = Fin.snoc p.2 p.1 := by
    intro p
    exact Fin.insertNth_last' p.1 p.2
  have hi : Integrable (fun u => (Simp (n+1) t).indicator f u) := (integrable_indicator_iff (simp_meas _ _)).2 (simp_int hf)
  have hi2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (Simp (n+1) t).indicator f (Fin.snoc p.2 p.1)) := by
    have := (hmp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.2 hi
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_def, hsy]
  rw [← integral_indicator (simp_meas _ _), ← (hmp.symm _).integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [hsy]
  erw [integral_prod _ hi2]
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Ioo 0 t
  · simp only [Set.indicator_of_mem hs]
    rw [← integral_indicator (simp_meas _ _)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Simp n s
    · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (snoc_simp.2 ⟨hs, hu⟩)]
    · simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem fun h => hu (snoc_simp.1 h).2]
  · simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem fun h => hs (snoc_simp.1 h).1]
    simp

/-- the `n`-event kernel is the integral over ordered times of the sum over label paths -/
theorem dk_simplex (a : K → ℝ) (B : Matrix K K ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (β α : K) :
    dk a B n t β α = ∫ u in Simp n t, ∑ γ : Fin (n+1) → K, if γ 0 = α ∧ γ (Fin.last n) = β then wt a B n u γ t else 0 := by
  induction n generalizing t β with
  | zero =>
    have hS : Simp 0 t = Set.univ := by ext u; simp [Simp, StrictMono]
    rw [hS, Measure.restrict_univ]
    have : ∀ u : Fin 0 → ℝ, (∑ γ : Fin 1 → K, if γ 0 = α ∧ γ (Fin.last 0) = β then wt a B 0 u γ t else 0) = dk a B 0 t β α := by
      intro u
      rw [Finset.sum_eq_single (fun _ => α)]
      · rw [wt_zero]; unfold dk; by_cases h : β = α
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro γ _ hγ; rw [if_neg]; rintro ⟨h, _⟩; apply hγ; funext i; rw [Subsingleton.elim i 0, h]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this, integral_const]
    simp [Measure.real, volume_pi]
  | succ n ih =>
    have hc : Continuous fun u : Fin (n+1) → ℝ => ∑ γ : Fin (n+2) → K, if γ 0 = α ∧ γ (Fin.last (n+1)) = β then wt a B (n+1) u γ t else 0 := by
      refine continuous_finset_sum _ fun γ _ => ?_
      split_ifs
      · exact wt_c a B (n+1) γ t
      · exact continuous_const
    rw [simp_succ ht hc]
    rw [dk_succ]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    have key : ∀ u : Fin n → ℝ, (∑ γ : Fin (n+2) → K, if γ 0 = α ∧ γ (Fin.last (n+1)) = β then wt a B (n+1) (Fin.snoc u s) γ t else 0)
        = ∑ κ, (Real.exp (-(t - s) * a β) : ℂ) * B β κ *
          ∑ γ : Fin (n+1) → K, if γ 0 = α ∧ γ (Fin.last n) = κ then wt a B n u γ s else 0 := by
      intro u
      rw [← (Fin.snocEquiv (fun _ : Fin (n+2) => K)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have e1 : ∀ (γ : Fin (n+1) → K) (b : K), (if (Fin.snocEquiv (fun _ : Fin (n+2) => K)) (b, γ) 0 = α ∧
          (Fin.snocEquiv (fun _ : Fin (n+2) => K)) (b, γ) (Fin.last (n+1)) = β then
          wt a B (n+1) (Fin.snoc u s) ((Fin.snocEquiv (fun _ : Fin (n+2) => K)) (b, γ)) t else 0)
          = if b = β then (if γ 0 = α then (Real.exp (-(t - s) * a β) : ℂ) * B β (γ (Fin.last n)) * wt a B n u γ s else 0) else 0 := by
        intro γ b
        have q0 : (Fin.snocEquiv (fun _ : Fin (n+2) => K)) (b, γ) = (Fin.snoc γ b : Fin (n+2) → K) := rfl
        have q1 : (Fin.snoc γ b : Fin (n+2) → K) 0 = γ 0 := by
          have : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
          rw [this, Fin.snoc_castSucc]
        rw [q0, q1, Fin.snoc_last]
        by_cases hb : b = β
        · subst hb; by_cases h0 : γ 0 = α
          · simp only [h0, and_self, if_true]
            rw [wt_succ, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc, Fin.init_snoc]
          · simp [h0]
        · simp [hb]
      simp only [e1, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_eq_single (γ (Fin.last n))]
      · by_cases h0 : γ 0 = α <;> simp [h0]
      · intro κ _ hκ; rw [if_neg fun h => hκ h.2.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [key]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun κ _ => ?_
      rw [integral_const_mul, ih hs.1 κ]
    · intro κ _
      refine Integrable.const_mul (simp_int ?_) _
      refine continuous_finset_sum _ fun γ _ => ?_
      split_ifs
      · exact wt_c a B n γ s
      · exact continuous_const

/-- **Event expansion in finite dimension** (l. 353-355). -/
theorem event_expansion (a : K → ℝ) (B : Matrix K K ℂ) {t : ℝ} (ht : 0 ≤ t) {E : Matrix K K ℂ}
    (hE : FH.A.IsExp ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) + B)) E) (β α : K) :
    HasSum (fun n => ∫ u in Simp n t, ∑ γ : Fin (n+1) → K, if γ 0 = α ∧ γ (Fin.last n) = β then wt a B n u γ t else 0) (E β α) := by
  have := (event_rec a B ht hE β α).1
  simpa only [dk_simplex a B _ ht] using this

/-- trace form: closed paths -/
theorem event_trace (a : K → ℝ) (B : Matrix K K ℂ) {t : ℝ} (ht : 0 ≤ t) {E : Matrix K K ℂ}
    (hE : FH.A.IsExp ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) + B)) E) :
    HasSum (fun n => ∑ α, ∫ u in Simp n t, ∑ γ : Fin (n+1) → K, if γ 0 = α ∧ γ (Fin.last n) = α then wt a B n u γ t else 0) E.trace :=
  hasSum_sum fun α _ => event_expansion a B ht hE α α

/-- **Positivity**: nonnegative off-diagonal weights give a nonnegative kernel (used for "positive folded XY semigroup"). -/
theorem kernel_nonneg (a : K → ℝ) (B : Matrix K K ℂ) (hB : ∀ i j, 0 ≤ (B i j).re ∧ (B i j).im = 0) {t : ℝ} (ht : 0 ≤ t)
    {E : Matrix K K ℂ} (hE : FH.A.IsExp ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) + B)) E) (β α : K) :
    0 ≤ (E β α).re ∧ (E β α).im = 0 := by
  have hB' : ∀ i j, B i j = ((B i j).re : ℂ) := fun i j => Complex.ext rfl (by simp [(hB i j).2])
  have h : ∀ n, ∀ s, 0 ≤ s → ∀ β, ∃ r : ℝ, 0 ≤ r ∧ dk a B n s β α = r := by
    intro n
    induction n with
    | zero => intro s _ β; unfold dk; split_ifs
              · exact ⟨_, (Real.exp_pos _).le, rfl⟩
              · exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      intro s hs β
      choose r hr0 hr using ih
      refine ⟨∫ x in (0:ℝ)..s, if hx : 0 ≤ x then ∑ γ, Real.exp (-(s - x) * a β) * (B β γ).re * r x hx γ else 0, ?_, ?_⟩
      · refine intervalIntegral.integral_nonneg hs fun x hx => ?_
        rw [dif_pos hx.1]
        exact Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hB _ _).1) (hr0 _ _ _)
      · rw [← intervalIntegral.integral_ofReal]
        rw [dk_succ]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hs] at hx
        simp only [dif_pos hx.1]
        push_cast
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [hr x hx.1 γ, ← hB' β γ]
  have h1 := (event_rec a B ht hE β α).1
  refine ⟨?_, ?_⟩
  · refine (Complex.hasSum_re h1).nonneg fun n => ?_
    obtain ⟨r, h0, h2⟩ := h n t ht β; rw [h2]; simpa using h0
  · refine (Complex.hasSum_im h1).unique ?_
    have : (fun n => (dk a B n t β α).im) = fun _ => 0 := by
      funext n; obtain ⟨r, h0, h2⟩ := h n t ht β; rw [h2]; simp
    rw [this]; exact hasSum_zero

#print axioms event_expansion
#print axioms event_trace
#print axioms kernel_nonneg
end FH.AR
