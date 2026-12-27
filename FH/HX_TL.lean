/-
FH.HX_TL: Duhamel's formula and `chi_dom`: if `Tr e^{-β(Y-hF)} ≤ Tr e^{-β(Y-2h²O)}` for all `h` and `⟨F⟩ = 0`, then `χ_F ≤ 8⟨O⟩`.
-/
import FH.HX_TD
import FH.HX_RE
import FH.AR_Event

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX
variable {n : Type} [Fintype n] [DecidableEq n]
lemma fpow {B : Matrix n n ℂ} (hB : Herm B) (k : ℕ) : B ^ k = HI.fcal B fun x => ((x ^ k : ℝ) : ℂ) := by
  induction k with
  | zero => rw [pow_zero]; simp only [pow_zero, Complex.ofReal_one]; exact (fcal_one hB).symm
  | succ k ih =>
    rw [pow_succ, ih]; nth_rewrite 2 [← fcal_id hB]
    rw [fcal_mul hB]; congr 1; funext x; push_cast; ring
lemma gsum {B : Matrix n n ℂ} (hB : Herm B) (β : ℝ) (i j : n) : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (B ^ k) i j) (gexp β B i j) := by
  have e : ∀ f : ℝ → ℂ, HI.fcal B f i j = ∑ l, eU B hB i l * f (eE B hB l) * star (eU B hB j l) := fun f => by
    rw [fcal_def hB, Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [mul_diagonal, conjTranspose_apply]
  have t : ∀ l, HasSum (fun k : ℕ => eU B hB i l * (((k.factorial : ℝ)⁻¹ * (-β * eE B hB l) ^ k : ℝ) : ℂ) * star (eU B hB j l)) (eU B hB i l * ((Real.exp (-β * eE B hB l) : ℝ) : ℂ) * star (eU B hB j l)) := fun l => by
    refine HasSum.mul_right _ (HasSum.mul_left _ ?_)
    refine Complex.hasSum_ofReal.mpr ?_
    have := NormedSpace.expSeries_div_hasSum_exp ℝ (-β * eE B hB l)
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 2 with k; rw [div_eq_inv_mul]
  have := hasSum_sum (s := Finset.univ) fun l _ => t l
  unfold gexp; rw [e]; convert this using 2 with k
  rw [fpow hB, e, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mul_pow]; push_cast; ring
section N
open FH.AR
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
/-- the exponential -/
def E (A : Matrix n n ℂ) : Matrix n n ℂ := NormedSpace.exp ℝ A
lemma E_cont {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ} (hf : ∀ i j, Continuous fun x => f x i j) (i j : n) : Continuous fun x => E (f x) i j := by
  have h1 : Continuous f := by
    have e : f = fun x => ∑ i, ∑ j, f x i j • (Matrix.single i j (1:ℂ)) := by
      funext x; nth_rewrite 1 [Matrix.matrix_eq_sum_single (f x)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e]; exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (hf i j).smul continuous_const
  have h2 : Continuous fun x => NormedSpace.exp ℝ (f x) := (NormedSpace.exp_continuous (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)).comp h1
  exact (ent i j).continuous.comp h2
lemma E_der (B : Matrix n n ℂ) (t : ℝ) : HD (fun s : ℝ => E (s • B)) (B * E (t • B)) t ∧ HD (fun s : ℝ => E (s • B)) (E (t • B) * B) t := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (ent i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t)
  · exact (ent i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) B t)
lemma E_sum (A : Matrix n n ℂ) (i j : n) : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (A ^ k) i j) (E A i j) := by
  have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A).mapL (ent i j)
  convert h using 2 with k
  rw [NormedSpace.expSeries_apply_eq, ent_apply]; rfl
end N
lemma gexp_exp {B : Matrix n n ℂ} (hB : Herm B) (β : ℝ) : gexp β B = E ((-β) • B) := by
  ext i j; refine (gsum hB β i j).unique ?_
  convert E_sum ((-β) • B) i j using 2 with k
  rw [smul_pow, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
lemma mcont {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ} (h : ∀ i j, Continuous fun x => f x i j) : Continuous f := continuous_matrix h
lemma E_c {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ} (h : Continuous f) : Continuous fun x => E (f x) := mcont (E_cont fun i j => h.matrix_elem i j)
/-- Duhamel -/
lemma duh {A B : Matrix n n ℂ} (β : ℝ) (R : Matrix n n ℂ) : ∫ s in (0:ℝ)..β, (R * (E ((-(β - s)) • A) * (A - B) * E ((-s) • B))).trace =
    (R * (E ((-β) • B) - E ((-β) • A))).trace := by
  have d1 : ∀ s, HD (fun s : ℝ => E ((-(β - s)) • A)) (E ((-(β - s)) • A) * A) s := fun s i j => by
    have h := (E_der A (-(β - s))).2 i j
    have g : HasDerivAt (fun s : ℝ => -(β - s)) 1 s := by simpa using ((hasDerivAt_id' s).const_sub β).fun_neg
    have := HasDerivAt.scomp (h := fun s : ℝ => -(β - s)) s h g; rw [one_smul] at this; exact this
  have d2 : ∀ s, HD (fun s : ℝ => E ((-s) • B)) (-(B * E ((-s) • B))) s := fun s i j => by
    have h := (E_der B (-s)).1 i j
    have := HasDerivAt.scomp (h := fun s : ℝ => -s) s h (hasDerivAt_neg s); rw [neg_one_smul] at this; exact this
  have d : ∀ s, HasDerivAt (fun s : ℝ => (R * (E ((-(β - s)) • A) * E ((-s) • B))).trace) ((R * (E ((-(β - s)) • A) * (A - B) * E ((-s) • B))).trace) s := fun s => by
    have h := (HD.const R s).mul ((d1 s).mul (d2 s))
    have t := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i i
    refine t.congr_deriv ?_
    show (0 * (E ((-(β - s)) • A) * E ((-s) • B)) + R * (E ((-(β - s)) • A) * A * E ((-s) • B) + E ((-(β - s)) • A) * -(B * E ((-s) • B)))).trace = _
    congr 1; noncomm_ring
  have ct : Continuous fun s : ℝ => (R * (E ((-(β - s)) • A) * (A - B) * E ((-s) • B))).trace := by
    have c1 : Continuous fun s : ℝ => E ((-(β - s)) • A) := E_c (by fun_prop)
    have c2 : Continuous fun s : ℝ => E ((-s) • B) := E_c (by fun_prop)
    exact Continuous.matrix_trace (continuous_const.matrix_mul ((c1.matrix_mul continuous_const).matrix_mul c2))
  have z : ∀ C : Matrix n n ℂ, E ((0:ℝ) • C) = 1 := fun C => by
    have h : Herm (0 : Matrix n n ℂ) := by unfold Herm; exact conjTranspose_zero
    have e := gexp_exp h 0; rw [smul_zero] at e
    rw [zero_smul, ← e]; unfold gexp; rw [show (fun x : ℝ => ((Real.exp (-0 * x) : ℝ) : ℂ)) = fun _ => 1 by funext x; simp]; exact fcal_one h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (ct.intervalIntegrable _ _)]
  simp only [sub_self, neg_zero, sub_zero, z, one_mul, mul_one, mul_sub, trace_sub]

lemma gvar2 [Nonempty n] {K G : Matrix n n ℂ} (hK : Herm K) (hG : Herm G) {β : ℝ} (hβ : 0 < β) : Real.log (pf β K) + β * (HI.gib β K G).re ≤ Real.log (pf β (K - G)) := by
  have h := gib_var (hK.sub hG) (rG_state hK β) hβ
  have e : freeE β (K - G) (rG β K) = freeE β K (rG β K) - (HI.gib β K G).re := by
    unfold freeE; rw [gib_rG, ex_sub', Complex.sub_re]; ring
  rw [e, freeE_rG hK hβ] at h
  have := mul_le_mul_of_nonneg_left h hβ.le
  have e1 : β * -(β⁻¹ * Real.log (pf β (K - G))) = -Real.log (pf β (K - G)) := by field_simp
  have e2 : β * (-(β⁻¹ * Real.log (pf β K)) - (HI.gib β K G).re) = -Real.log (pf β K) - β * (HI.gib β K G).re := by field_simp
  rw [e1, e2] at this; linarith

theorem chi_dom [Nonempty n] {Y F O : Matrix n n ℂ} (hY : Herm Y) (hF : Herm F) (hO : Herm O) {β : ℝ} (hβ : 0 < β) (h0 : (HI.gib β Y F).re = 0)
    (hd : ∀ h : ℝ, pf β (Y - (h:ℂ) • F) ≤ pf β (Y - ((2 * h^2 : ℝ):ℂ) • O)) : chiF β Y F ≤ 8 * (HI.gib β Y O).re := by
  have hYh : ∀ h : ℝ, Herm (Y - (h:ℂ) • F) := fun h => hY.sub (hF.rsmul h)
  have hYo : ∀ h : ℝ, Herm (Y - (h:ℂ) • O) := fun h => hY.sub (hO.rsmul h)
  have Z0 : 0 < pf β Y := pf_pos hY β
  -- continuity
  have gc : ∀ {G : Matrix n n ℂ}, Herm G → ∀ X : Matrix n n ℂ, Continuous fun h : ℝ => (gexp β (Y - (h:ℂ) • G) * X).trace.re := fun {G} hG X => by
    have : (fun h : ℝ => (gexp β (Y - (h:ℂ) • G) * X).trace.re) = fun h : ℝ => (E ((-β) • (Y - (h:ℂ) • G)) * X).trace.re := by funext h; rw [gexp_exp (hY.sub (hG.rsmul h))]
    rw [this]
    exact Complex.continuous_re.comp (Continuous.matrix_trace (Continuous.matrix_mul (E_c (by fun_prop)) continuous_const))
  have pc : ∀ {G : Matrix n n ℂ}, Herm G → Continuous fun h : ℝ => pf β (Y - (h:ℂ) • G) := fun {G} hG => by have := gc hG 1; simpa only [mul_one] using this
  have mg : ∀ {G : Matrix n n ℂ}, Herm G → ∀ X : Matrix n n ℂ, Continuous fun h : ℝ => (HI.gib β (Y - (h:ℂ) • G) X).re := fun {G} hG X => by
    have : (fun h : ℝ => (HI.gib β (Y - (h:ℂ) • G) X).re) = fun h : ℝ => (gexp β (Y - (h:ℂ) • G) * X).trace.re / pf β (Y - (h:ℂ) • G) := by
      funext h; unfold HI.gib; rw [Complex.div_ofReal_re]
    rw [this]; exact (gc hG X).div (pc hG) fun h => (pf_pos (hY.sub (hG.rsmul h)) β).ne'
  -- the integral
  let g : ℝ → ℝ → ℝ := fun h s => (F * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • Y))).trace.re
  have gct : Continuous (Function.uncurry g) := by
    refine Complex.continuous_re.comp (Continuous.matrix_trace (Continuous.matrix_mul continuous_const (Continuous.matrix_mul (Continuous.matrix_mul (E_c ?_) continuous_const) (E_c ?_))))
    · fun_prop
    · fun_prop
  have Ic : Continuous fun h : ℝ => ∫ s in (0:ℝ)..β, g h s := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' gct 0 β
  have D : ∀ h : ℝ, h * ∫ s in (0:ℝ)..β, g h s = (HI.gib β (Y - (h:ℂ) • F) F).re * pf β (Y - (h:ℂ) • F) := fun h => by
    have d := duh (A := Y - (h:ℂ) • F) (B := Y) β F
    rw [← gexp_exp hY, ← gexp_exp (hYh h)] at d
    have e : ∀ s, (F * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * (Y - (h:ℂ) • F - Y) * E ((-s) • Y))).trace = (-(h:ℂ)) * (F * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • Y))).trace := fun s => by
      rw [show Y - (h:ℂ) • F - Y = (-(h:ℂ)) • F by rw [neg_smul]; abel, mul_smul_comm, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    simp only [e] at d
    rw [intervalIntegral.integral_const_mul] at d
    have hc : IntervalIntegrable (fun s : ℝ => (F * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • Y))).trace) volume 0 β := by
      refine Continuous.intervalIntegrable (Continuous.matrix_trace (Continuous.matrix_mul continuous_const (Continuous.matrix_mul (Continuous.matrix_mul (E_c ?_) continuous_const) (E_c ?_)))) _ _
      · fun_prop
      · fun_prop
    have r : (∫ s in (0:ℝ)..β, (F * (E ((-(β - s)) • (Y - (h:ℂ) • F)) * F * E ((-s) • Y))).trace).re = ∫ s in (0:ℝ)..β, g h s := by
      have := Complex.reCLM.intervalIntegral_comp_comm hc; exact this.symm
    have d' := congrArg Complex.re d
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, r, mul_sub, trace_sub, Complex.sub_re] at d'
    have z : (F * gexp β Y).trace.re = 0 := by
      unfold HI.gib at h0; rw [Complex.div_ofReal_re, div_eq_zero_iff] at h0
      rw [trace_mul_comm]; exact h0.resolve_right Z0.ne'
    have q : (HI.gib β (Y - (h:ℂ) • F) F).re * pf β (Y - (h:ℂ) • F) = (F * gexp β (Y - (h:ℂ) • F)).trace.re := by
      unfold HI.gib; rw [Complex.div_ofReal_re, div_mul_cancel₀ _ (pf_pos (hYh h) β).ne', trace_mul_comm]
    rw [q]; rw [z] at d'; linarith
  have chi0 : (∫ s in (0:ℝ)..β, g 0 s) = chiF β Y F * pf β Y := by
    unfold chiF; rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g]
    rw [Complex.ofReal_zero, zero_smul, sub_zero, ← gexp_exp hY, ← gexp_exp hY]
    unfold HI.gib; rw [Complex.div_ofReal_re, div_mul_cancel₀ _ Z0.ne']; congr 1
    have a : gexp β Y * gexp (-s) Y = gexp (β - s) Y := by unfold gexp; rw [fcal_mul hY]; congr 1; funext x; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    calc _ = (gexp (β - s) Y * F * gexp s Y * F).trace := by rw [trace_mul_comm]
      _ = _ := by rw [← a]; simp only [mul_assoc]
  -- the bound for `h > 0`
  have B : ∀ h : ℝ, 0 < h → (∫ s in (0:ℝ)..β, g h s) ≤ 8 * (HI.gib β (Y - ((8 * h^2 : ℝ):ℂ) • O) O).re * pf β (Y - (h:ℂ) • F) := fun h hh => by
    have a1 := gvar2 (hYh h) (hF.rsmul h) hβ
    have a2 := gvar2 hY (hF.rsmul h) hβ
    have a3 := gvar2 (hYo (8 * h^2)) (hO.rsmul (-(8 * h^2))) hβ
    rw [gib_smul', Complex.re_ofReal_mul] at a1 a2 a3
    rw [h0, mul_zero, mul_zero, add_zero] at a2
    have e1 : Y - (h:ℂ) • F - (h:ℂ) • F = Y - ((2 * h : ℝ):ℂ) • F := by push_cast; module
    have e3 : Y - ((8 * h^2 : ℝ):ℂ) • O - ((-(8 * h^2) : ℝ):ℂ) • O = Y := by push_cast; module
    rw [e1] at a1; rw [e3] at a3
    have a4 := Real.log_le_log (pf_pos (hYh _) β) (hd (2 * h))
    rw [show 2 * (2 * h)^2 = 8 * h^2 by ring] at a4
    have k : β * (h * (HI.gib β (Y - (h:ℂ) • F) F).re) ≤ β * (8 * h^2 * (HI.gib β (Y - ((8 * h^2 : ℝ):ℂ) • O) O).re) := by linarith
    have k2 := le_of_mul_le_mul_left k hβ
    have k3 : (HI.gib β (Y - (h:ℂ) • F) F).re ≤ h * (8 * (HI.gib β (Y - ((8 * h^2 : ℝ):ℂ) • O) O).re) := le_of_mul_le_mul_left (by linarith) hh
    have Zh := pf_pos (hYh h) β
    have k4 := mul_le_mul_of_nonneg_right k3 Zh.le
    rw [← D h] at k4
    exact le_of_mul_le_mul_left (by linarith) hh
  have lim1 : Tendsto (fun h : ℝ => ∫ s in (0:ℝ)..β, g h s) (𝓝[>] 0) (𝓝 (∫ s in (0:ℝ)..β, g 0 s)) := (Ic.tendsto 0).mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun h : ℝ => 8 * (HI.gib β (Y - ((8 * h^2 : ℝ):ℂ) • O) O).re * pf β (Y - (h:ℂ) • F)) (𝓝[>] 0) (𝓝 (8 * (HI.gib β Y O).re * pf β Y)) := by
    have c : Continuous fun h : ℝ => 8 * (HI.gib β (Y - ((8 * h^2 : ℝ):ℂ) • O) O).re * pf β (Y - (h:ℂ) • F) := (continuous_const.mul ((mg hO O).comp (by fun_prop : Continuous fun h : ℝ => 8 * h^2))).mul (pc hF)
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa using this
  have := le_of_tendsto_of_tendsto lim1 lim2 (eventually_nhdsWithin_of_forall fun h hh => B h hh)
  rw [chi0] at this; exact le_of_mul_le_mul_right this Z0
end FH.HX.Pm
#print axioms FH.HX.Pm.chi_dom
