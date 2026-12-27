/-
FH.HX_WF: clause `poin` of `FHE.Sob` (Poincare's inequality on the unit cube with the sharp constant `1/π`). No axioms, no `sorry`.
-/
import FH.HX_WE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-! ## one dimension -/
lemma dir_a {G g : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x) (hg : Continuous g) (h0 : G 0 = 0) (h1 : G 1 = 0) {a : ℝ} (ha : 0 < a) (ha' : a < Real.pi) : a ^ 2 * ∫ x in (0:ℝ)..1, G x ^ 2 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 := by
  set b := (Real.pi - a) / 2 with hb
  have b0 : 0 < b := by rw [hb]; linarith
  have Gc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have spos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < Real.sin (a * x + b) := fun x hx => Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1]) (by rw [hb]; nlinarith [hx.2])
  have dH : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun x => a * (Real.cos (a * x + b) / Real.sin (a * x + b)) * G x ^ 2)
      (a * ((-Real.sin (a * x + b) * a * Real.sin (a * x + b) - Real.cos (a * x + b) * (Real.cos (a * x + b) * a)) / Real.sin (a * x + b) ^ 2) * G x ^ 2 + a * (Real.cos (a * x + b) / Real.sin (a * x + b)) * (2 * G x * g x)) x := fun x hx => by
    have l : HasDerivAt (fun x : ℝ => a * x + b) a x := by simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have h := ((l.cos.div l.sin (spos x hx).ne').const_mul a).mul ((hG x).pow 2)
    refine h.congr_deriv ?_
    simp
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (φ := fun x => g x ^ 2 - a ^ 2 * G x ^ 2) zero_le_one (fun x hx => (dH x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dH x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt) ((by fun_prop : Continuous fun x => g x ^ 2 - a ^ 2 * G x ^ 2).continuousOn.integrableOn_compact isCompact_Icc) (fun x hx => by
      have s := spos x (Set.Ioo_subset_Icc_self hx)
      set S := Real.sin (a * x + b); set C := Real.cos (a * x + b)
      have e : (-S * a * S - C * (C * a)) / S ^ 2 = -a * (1 + (C / S) ^ 2) := by field_simp; ring
      rw [e]; nlinarith [sq_nonneg (g x - a * (C / S) * G x)])
  simp only [h0, h1] at key
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => g x ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun x => a ^ 2 * G x ^ 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at key
  linarith
/-- Dirichlet (Wirtinger) -/
lemma dir_pi {G g : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x) (hg : Continuous g) (h0 : G 0 = 0) (h1 : G 1 = 0) : Real.pi ^ 2 * ∫ x in (0:ℝ)..1, G x ^ 2 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have t : Tendsto (fun a : ℝ => a ^ 2 * ∫ x in (0:ℝ)..1, G x ^ 2) (𝓝[<] Real.pi) (𝓝 (Real.pi ^ 2 * ∫ x in (0:ℝ)..1, G x ^ 2)) :=
    ((continuous_pow 2).mul continuous_const).continuousAt.continuousWithinAt
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with a ha
  exact dir_a hG hg h0 h1 ha.1 ha.2
/-- Neumann -/
lemma neu1 {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') : (∫ x in (0:ℝ)..1, f x ^ 2) - (∫ x in (0:ℝ)..1, f x) ^ 2 ≤ (Real.pi ^ 2)⁻¹ * ∫ x in (0:ℝ)..1, f' x ^ 2 := by
  have fc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set m := ∫ x in (0:ℝ)..1, f x with hm
  let G : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, (f t - m)
  have cg : Continuous fun t => f t - m := by fun_prop
  have hG : ∀ x, HasDerivAt G (f x - m) x := fun x => intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _) (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have Gc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have G0 : G 0 = 0 := intervalIntegral.integral_same
  have G1 : G 1 = 0 := by
    show ∫ t in (0:ℝ)..1, (f t - m) = 0
    rw [intervalIntegral.integral_sub (fc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]; simp [← hm]
  have D := dir_pi hG cg G0 G1
  have ii : ∀ {h : ℝ → ℝ}, Continuous h → IntervalIntegrable h volume 0 1 := fun h => h.intervalIntegrable _ _
  have P := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := fun x => f x - m) (u' := f') (v := G) (v' := fun x => f x - m) (fun x _ => (hf x).sub_const m) (fun x _ => hG x) (ii hf') (ii cg)
  rw [G0, G1, mul_zero, mul_zero, sub_zero, zero_sub] at P
  have p2 : (0:ℝ) < Real.pi ^ 2 := by positivity
  have Y : -∫ x in (0:ℝ)..1, f' x * G x ≤ (Real.pi ^ 2 * (∫ x in (0:ℝ)..1, G x ^ 2) + (Real.pi ^ 2)⁻¹ * ∫ x in (0:ℝ)..1, f' x ^ 2) / 2 := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun x _ => ?_
    have h := sq_nonneg (Real.pi * G x + Real.pi⁻¹ * f' x)
    have e : (Real.pi * G x + Real.pi⁻¹ * f' x) ^ 2 = Real.pi ^ 2 * G x ^ 2 + (Real.pi ^ 2)⁻¹ * f' x ^ 2 + 2 * (f' x * G x) := by field_simp; ring
    rw [e] at h; linarith
  have E : ∫ x in (0:ℝ)..1, (f x - m) ^ 2 = (∫ x in (0:ℝ)..1, f x ^ 2) - m ^ 2 := by
    have e : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul, ← hm]; simp; ring
  have E' : ∫ x in (0:ℝ)..1, (f x - m) * (f x - m) = ∫ x in (0:ℝ)..1, (f x - m) ^ 2 := by congr 1; funext x; ring
  rw [E'] at P; rw [← E]; linarith

/-! ## products -/
lemma mean_sq {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] {L : Set Y} (hL : IsCompact L) (mL : MeasurableSet L) (h1 : ν.real L = 1)
    {f : Y → ℝ} (hf : Continuous f) (m : ℝ) : ∫ y in L, (f y - m) ^ 2 ∂ν = (∫ y in L, f y ^ 2 ∂ν) - 2 * m * (∫ y in L, f y ∂ν) + m ^ 2 := by
  have io : ∀ {g : Y → ℝ}, Continuous g → IntegrableOn g L ν := fun h => h.continuousOn.integrableOn_compact hL
  have e : ∀ y, (f y - m) ^ 2 = f y ^ 2 - 2 * m * f y + m ^ 2 := fun y => by ring
  simp only [e]
  rw [integral_add (io (by fun_prop)) (io (by fun_prop)), integral_sub (io (by fun_prop)) (io (by fun_prop)), integral_const_mul, setIntegral_const, h1, one_smul]
/-- the variance of a function of two variables is at most the sum of the mean partial variances -/
lemma var_prod {X Y : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [SFinite μ] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L) (mK : MeasurableSet K) (mL : MeasurableSet L) (k1 : μ.real K = 1) (l1 : ν.real L = 1)
    {F : X → Y → ℝ} (hF : Continuous fun z : X × Y => F z.1 z.2) :
    (∫ y in L, ∫ x in K, F x y ^ 2 ∂μ ∂ν) - (∫ y in L, ∫ x in K, F x y ∂μ ∂ν) ^ 2 ≤ (∫ y in L, ((∫ x in K, F x y ^ 2 ∂μ) - (∫ x in K, F x y ∂μ) ^ 2) ∂ν) + ∫ x in K, ((∫ y in L, F x y ^ 2 ∂ν) - (∫ y in L, F x y ∂ν) ^ 2) ∂μ := by
  have ioY : ∀ {g : Y → ℝ}, Continuous g → IntegrableOn g L ν := fun h => h.continuousOn.integrableOn_compact hL
  have ioX : ∀ {g : X → ℝ}, Continuous g → IntegrableOn g K μ := fun h => h.continuousOn.integrableOn_compact hK
  have pY : ∀ {G : X → Y → ℝ}, Continuous (fun z : X × Y => G z.1 z.2) → Continuous fun y => ∫ x in K, G x y ∂μ := fun {G} h => continuous_parametric_integral_of_continuous (f := fun y x => G x y) (h.comp continuous_swap) hK
  have pX : ∀ {G : X → Y → ℝ}, Continuous (fun z : X × Y => G z.1 z.2) → Continuous fun x => ∫ y in L, G x y ∂ν := fun {G} h => continuous_parametric_integral_of_continuous (f := G) h hL
  have sw : ∀ {G : X → Y → ℝ}, Continuous (fun z : X × Y => G z.1 z.2) → ∫ y in L, ∫ x in K, G x y ∂μ ∂ν = ∫ x in K, ∫ y in L, G x y ∂ν ∂μ := fun {G} h => by
    refine (integral_integral_swap (f := G) ?_).symm
    rw [Measure.prod_restrict]
    exact h.continuousOn.integrableOn_compact (hK.prod hL)
  have cF2 : Continuous fun z : X × Y => F z.1 z.2 ^ 2 := hF.pow 2
  set A : Y → ℝ := fun y => ∫ x in K, F x y ∂μ
  set B : X → ℝ := fun x => ∫ y in L, F x y ∂ν
  have cA : Continuous A := pY hF
  have cB : Continuous B := pX hF
  set m := ∫ y in L, A y ∂ν with hm
  have hmB : m = ∫ x in K, B x ∂μ := sw hF
  have e1 : ∫ y in L, ((∫ x in K, F x y ^ 2 ∂μ) - A y ^ 2) ∂ν = (∫ y in L, ∫ x in K, F x y ^ 2 ∂μ ∂ν) - ∫ y in L, A y ^ 2 ∂ν := integral_sub (ioY (pY cF2)) (ioY (cA.pow 2))
  have e2 : (∫ y in L, A y ^ 2 ∂ν) - m ^ 2 = ∫ y in L, (A y - m) ^ 2 ∂ν := by rw [mean_sq hL mL l1 cA, ← hm]; ring
  have cFB : Continuous fun z : X × Y => F z.1 z.2 - B z.1 := hF.sub (cB.comp continuous_fst)
  have e3 : ∀ y, (A y - m) ^ 2 ≤ ∫ x in K, (F x y - B x) ^ 2 ∂μ := fun y => by
    have cy : Continuous fun x => F x y := hF.comp (continuous_id.prodMk continuous_const)
    have : A y - m = ∫ x in K, (F x y - B x) ∂μ := by rw [hmB]; exact (integral_sub (ioX cy) (ioX cB)).symm
    rw [this]
    have h := mean_sq hK mK k1 (cy.sub cB) (∫ x in K, (F x y - B x) ∂μ)
    have h0 : 0 ≤ ∫ x in K, (F x y - B x - ∫ x in K, (F x y - B x) ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simp only [Pi.sub_apply] at h
    rw [h] at h0; nlinarith
  have e4 : ∫ y in L, (A y - m) ^ 2 ∂ν ≤ ∫ y in L, ∫ x in K, (F x y - B x) ^ 2 ∂μ ∂ν := setIntegral_mono_on (ioY (by fun_prop)) (ioY (pY (cFB.pow 2))) mL fun y _ => e3 y
  rw [sw (cFB.pow 2)] at e4
  have e5 : ∀ x, ∫ y in L, (F x y - B x) ^ 2 ∂ν = (∫ y in L, F x y ^ 2 ∂ν) - B x ^ 2 := fun x => by
    rw [mean_sq hL mL l1 (f := fun y => F x y) (hF.comp (continuous_const.prodMk continuous_id))]; ring
  simp only [e5] at e4
  linarith

/-! ## the unit box in dimension `n` -/
abbrev Bx (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1
def pd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)
lemma pd_cont {n : ℕ} {f : (Fin n → ℝ) → ℝ} (h : ContDiff ℝ 1 f) (i : Fin n) : Continuous (pd f i) := (h.continuous_fderiv le_rfl).clm_apply continuous_const
/-- insertion of a tail -/
def tlW (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i
lemma cons_eq {n : ℕ} (t : ℝ) (p : Fin n → ℝ) : (Fin.cons t p : Fin (n + 1) → ℝ) = t • (Pi.single 0 1 : Fin (n + 1) → ℝ) + tlW n p := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp [tlW]
  · simp [tlW]
lemma tl_single {n : ℕ} (j : Fin n) : tlW n (Pi.single j 1) = Pi.single j.succ 1 := by
  funext i; refine Fin.cases ?_ (fun k => ?_) i
  · simp [tlW, Pi.single_apply, Fin.ext_iff]
  · simp [tlW, Pi.single_apply]
lemma cons_c (n : ℕ) : Continuous fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) := by
  simp only [cons_eq]; fun_prop
lemma insZ {n : ℕ} (t : ℝ) (p : Fin n → ℝ) : (Fin.insertNth (α := fun _ => ℝ) 0 t p : Fin (n + 1) → ℝ) = Fin.cons t p := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [← Fin.succAbove_zero_apply, Fin.insertNth_apply_succAbove]; simp
lemma box_fub {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Continuous g) : ∫ x in Bx (n + 1), g x = ∫ p in Bx n, ∫ t in Set.Icc (0:ℝ) 1, g (Fin.cons t p) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have ps : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' (Bx (n + 1)) = Set.Icc (0:ℝ) 1 ×ˢ Bx n := by
    ext ⟨t, p⟩
    show (Fin.insertNth (α := fun _ => ℝ) 0 t p : Fin (n + 1) → ℝ) ∈ Bx (n + 1) ↔ _
    rw [insZ]
    simp only [Set.mem_Icc, Set.mem_prod, Pi.le_def, Fin.forall_fin_succ]; simp; tauto
  rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), ps]
  have hi : IntegrableOn (fun z : ℝ × (Fin n → ℝ) => g (Fin.cons z.1 z.2)) (Set.Icc (0:ℝ) 1 ×ˢ Bx n) := (hg.comp (cons_c n)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (integral_prod_symm _ hi)
  show g (Fin.insertNth (α := fun _ => ℝ) 0 z.1 z.2) = _; rw [insZ]
lemma box_vol (n : ℕ) : (volume : Measure (Fin n → ℝ)).real (Bx n) = 1 := by
  have : Bx n = Set.univ.pi fun _ => Set.Icc (0:ℝ) 1 := (Set.pi_univ_Icc 0 1).symm
  rw [this, Measure.real, volume_pi_pi]; simp
theorem poin_box : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 f → (∫ x in Bx n, f x ^ 2) - (∫ x in Bx n, f x) ^ 2 ≤ (Real.pi ^ 2)⁻¹ * ∑ i, ∫ x in Bx n, pd f i x ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro f _
    have e : ∀ g : (Fin 0 → ℝ) → ℝ, ∫ x in Bx 0, g x = g 0 := fun g => by
      rw [show g = fun _ => g 0 from funext fun x => congrArg g (Subsingleton.elim _ _), setIntegral_const, box_vol, one_smul]
    rw [e, e]; simp
  | succ n ih =>
    intro f hf
    have fc := hf.continuous
    have cc := cons_c n
    have cF : Continuous fun z : ℝ × (Fin n → ℝ) => f (Fin.cons z.1 z.2) := fc.comp cc
    have V := var_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ))) (K := Set.Icc (0:ℝ) 1) (L := Bx n) isCompact_Icc isCompact_Icc measurableSet_Icc measurableSet_Icc (by simp) (box_vol n) (F := fun t p => f (Fin.cons t p)) cF
    rw [box_fub (fc.pow 2), box_fub fc, Fin.sum_univ_succ, mul_add]
    refine V.trans (add_le_add ?_ ?_)
    · rw [box_fub ((pd_cont hf 0).pow 2), ← integral_const_mul]
      have cd : Continuous fun z : ℝ × (Fin n → ℝ) => pd f 0 (Fin.cons z.1 z.2) := (pd_cont hf 0).comp cc
      have pY : ∀ {G : ℝ → (Fin n → ℝ) → ℝ}, Continuous (fun z : ℝ × (Fin n → ℝ) => G z.1 z.2) → Continuous fun y => ∫ x in Set.Icc (0:ℝ) 1, G x y := fun {G} h => continuous_parametric_integral_of_continuous (f := fun y x => G x y) (h.comp continuous_swap) isCompact_Icc
      refine setIntegral_mono_on (((pY (G := fun t p => f (Fin.cons t p) ^ 2) (cF.pow 2)).sub ((pY (G := fun t p => f (Fin.cons t p)) cF).pow 2)).continuousOn.integrableOn_compact isCompact_Icc) ((continuous_const.mul (pY (G := fun t p => pd f 0 (Fin.cons t p) ^ 2) (cd.pow 2))).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun p _ => ?_
      have := neu1 (f := fun t => f (Fin.cons t p)) (f' := fun t => pd f 0 (Fin.cons t p)) (fun t => by
        have h1 : HasDerivAt (fun t : ℝ => (Fin.cons t p : Fin (n + 1) → ℝ)) (Pi.single 0 1) t := by
          rw [show (fun t : ℝ => (Fin.cons t p : Fin (n + 1) → ℝ)) = fun t => t • (Pi.single 0 1 : Fin (n + 1) → ℝ) + tlW n p from funext fun t => cons_eq t p]
          have := ((hasDerivAt_id t).smul_const (Pi.single 0 1 : Fin (n + 1) → ℝ)).add_const (tlW n p)
          rw [one_smul] at this; exact this
        exact ((hf.differentiable le_rfl) (Fin.cons t p)).hasFDerivAt.comp_hasDerivAt t h1) (cd.comp (continuous_id.prodMk continuous_const))
      simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at this
      exact this
    · have pX : ∀ {G : ℝ → (Fin n → ℝ) → ℝ}, Continuous (fun z : ℝ × (Fin n → ℝ) => G z.1 z.2) → Continuous fun x => ∫ y in Bx n, G x y := fun {G} h => continuous_parametric_integral_of_continuous (f := G) h isCompact_Icc
      have cd : ∀ j : Fin n, Continuous fun z : ℝ × (Fin n → ℝ) => pd f j.succ (Fin.cons z.1 z.2) := fun j => (pd_cont hf j.succ).comp cc
      have sw : ∀ j : Fin n, ∫ x in Bx (n + 1), pd f j.succ x ^ 2 = ∫ t in Set.Icc (0:ℝ) 1, ∫ p in Bx n, pd f j.succ (Fin.cons t p) ^ 2 := fun j => by
        rw [box_fub ((pd_cont hf j.succ).pow 2)]
        refine (integral_integral_swap (f := fun (t : ℝ) (p : Fin n → ℝ) => pd f j.succ (Fin.cons t p) ^ 2) ?_).symm
        rw [Measure.prod_restrict]
        exact ((cd j).pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      simp only [sw]
      rw [← integral_finset_sum _ fun j _ => (pX (G := fun t p => pd f j.succ (Fin.cons t p) ^ 2) ((cd j).pow 2)).continuousOn.integrableOn_compact isCompact_Icc, ← integral_const_mul]
      refine setIntegral_mono_on (((pX (G := fun t p => f (Fin.cons t p) ^ 2) (cF.pow 2)).sub ((pX (G := fun t p => f (Fin.cons t p)) cF).pow 2)).continuousOn.integrableOn_compact isCompact_Icc) ((continuous_const.mul (continuous_finset_sum _ fun j _ => pX (G := fun t p => pd f j.succ (Fin.cons t p) ^ 2) ((cd j).pow 2))).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun t _ => ?_
      have hd : ∀ p, HasFDerivAt (fun p : Fin n → ℝ => (Fin.cons t p : Fin (n + 1) → ℝ)) (tlW n) p := fun p => by
        rw [show (fun p : Fin n → ℝ => (Fin.cons t p : Fin (n + 1) → ℝ)) = fun p => t • (Pi.single 0 1 : Fin (n + 1) → ℝ) + tlW n p from funext fun p => cons_eq t p]
        exact (tlW n).hasFDerivAt.const_add _
      have cp : ContDiff ℝ 1 fun p : Fin n → ℝ => f (Fin.cons t p) := by
        rw [show (fun p : Fin n → ℝ => f (Fin.cons t p)) = fun p => f (t • (Pi.single 0 1 : Fin (n + 1) → ℝ) + tlW n p) from funext fun p => by rw [cons_eq] ]
        exact hf.comp (contDiff_const.add (tlW n).contDiff)
      have := ih _ cp
      have pe : ∀ (j : Fin n) p, pd (fun p : Fin n → ℝ => f (Fin.cons t p)) j p = pd f j.succ (Fin.cons t p) := fun j p => by
        have h2 := ((hf.differentiable le_rfl) (Fin.cons t p)).hasFDerivAt.comp p (hd p)
        unfold pd; rw [show (fun p : Fin n → ℝ => f (Fin.cons t p)) = f ∘ fun p => Fin.cons t p from rfl, h2.fderiv]
        simp only [ContinuousLinearMap.comp_apply, tl_single]
      simp only [pe] at this
      exact this
lemma Q_box : Q =ᵐ[volume] Bx 3 := by
  have e1 : Q = Set.univ.pi fun _ : Fin 3 => Set.Ioo (0:ℝ) 1 := by ext x; simp [Q, Set.mem_pi]
  rw [e1]; exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (f := 0) (g := 1)
lemma poin_smooth {f : V → ℝ} (hf : Smooth f) : (∫ x in Q, f x ^ 2) - (∫ x in Q, f x) ^ 2 ≤ (Real.pi ^ 2)⁻¹ * en Q (grad f) := by
  have h := poin_box 3 f (hf.of_le (by simp))
  have e : en Q (grad f) = ∑ i, ∫ x in Q, grad f x i ^ 2 := by unfold en sq; exact integral_finset_sum _ fun i _ => ((L2v_cont (grad_cont' hf)).comp i).isq
  rw [e]; simp only [setIntegral_congr_set Q_box]; exact h
lemma L2s_int {u : V → ℝ} (h : L2s Q u) : IntegrableOn u Q := by simpa using h.mul (L2s_cont (continuous_const (y := (1:ℝ))))
lemma volQ1 : volume.real Q = 1 := by rw [Measure.real, measure_congr Q_box]; exact box_vol 3
lemma jenQ {u : V → ℝ} (h : L2s Q u) : |∫ x in Q, u x| ≤ Real.sqrt (∫ x in Q, u x ^ 2) := by
  have := css h (L2s_cont (continuous_const (y := (1:ℝ))))
  simpa [volQ1] using this
lemma sc_tri {u v : V → ℝ} (hu : L2s Q u) (hv : L2s Q v) : Real.sqrt (∫ x in Q, (u x + v x) ^ 2) ≤ Real.sqrt (∫ x in Q, u x ^ 2) + Real.sqrt (∫ x in Q, v x ^ 2) := by
  have c := (abs_le.1 (css hu hv)).2
  have e : ∫ x in Q, (u x + v x) ^ 2 = (∫ x in Q, u x ^ 2) + 2 * (∫ x in Q, u x * v x) + ∫ x in Q, v x ^ 2 := by
    have i1 : IntegrableOn (fun x => u x ^ 2 + 2 * (u x * v x)) Q := hu.isq.add ((hu.mul hv).const_mul 2)
    rw [← integral_const_mul, ← integral_add hu.isq ((hu.mul hv).const_mul 2)]
    exact Eq.trans (integral_congr_ae (Eventually.of_forall fun x => by ring)) (integral_add i1 hv.isq)
  have p1 : 0 ≤ ∫ x in Q, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have p2 : 0 ≤ ∫ x in Q, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [e]; nlinarith [Real.sq_sqrt p1, Real.sq_sqrt p2]
lemma sc_h1 (u : V → ℝ) (p : V → V) : Real.sqrt (∫ x in Q, u x ^ 2) ≤ h1 u p := Real.sqrt_le_sqrt (by linarith [en_nn Q p])
/-- clause `poin` -/
theorem sob_poin (u : V → ℝ) (p : V → V) (h : W12 Q u p) (h0 : ∫ x in Q, u x = 0) : ∫ x in Q, u x ^ 2 ≤ (Real.pi ^ 2)⁻¹ * en Q p := by
  have pp := Real.pi_pos
  have main : Real.sqrt (∫ x in Q, u x ^ 2) ≤ Real.pi⁻¹ * Real.sqrt (en Q p) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set d := ε / (2 + Real.pi⁻¹) with hd
    have pi' : 0 < Real.pi⁻¹ := by positivity
    have d0 : 0 < d := by positivity
    obtain ⟨f, sf, hf⟩ := sob_dens u p h d d0
    have wf := sob_smW f sf
    have wd := wf.sub h
    have a1 : Real.sqrt (∫ x in Q, (f x - u x) ^ 2) ≤ d := (sc_h1 _ _).trans hf.le
    have a2 : Real.sqrt (en Q fun x => grad f x - p x) ≤ d := (en_le_h1 _ _).trans hf.le
    have a3 : |∫ x in Q, f x| ≤ d := by
      have := jenQ wd.fn
      rw [integral_sub (L2s_int wf.fn) (L2s_int h.fn), h0, sub_zero] at this; exact this.trans a1
    have a4 : Real.sqrt (en Q (grad f)) ≤ Real.sqrt (en Q p) + d := by
      have := en_tri h.gr wd.gr
      simp only [add_sub_cancel] at this; linarith
    have a5 : Real.sqrt (∫ x in Q, u x ^ 2) ≤ Real.sqrt (∫ x in Q, f x ^ 2) + d := by
      have := sc_tri wf.fn (wd.fn.smul (-1))
      have e1 : ∀ x, f x + -1 * (f x - u x) = u x := fun x => by ring
      have e2 : ∀ x, (-1 * (f x - u x)) ^ 2 = (f x - u x) ^ 2 := fun x => by ring
      simp only [e1, e2] at this; linarith
    have a6 : Real.sqrt (∫ x in Q, f x ^ 2) ≤ Real.pi⁻¹ * Real.sqrt (en Q (grad f)) + d := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have b := poin_smooth sf
      have b2 : (∫ x in Q, f x) ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
      have b3 : (Real.pi⁻¹ * Real.sqrt (en Q (grad f))) ^ 2 = (Real.pi ^ 2)⁻¹ * en Q (grad f) := by rw [mul_pow, Real.sq_sqrt (en_nn _ _), inv_pow]
      have b4 : 0 ≤ Real.pi⁻¹ * Real.sqrt (en Q (grad f)) := by positivity
      nlinarith
    calc _ ≤ Real.pi⁻¹ * (Real.sqrt (en Q p) + d) + d + d := by
          refine a5.trans (add_le_add_right (a6.trans (add_le_add_right (mul_le_mul_of_nonneg_left a4 pi'.le) _)) _)
      _ = Real.pi⁻¹ * Real.sqrt (en Q p) + d * (2 + Real.pi⁻¹) := by ring
      _ = _ := by rw [hd]; field_simp
  have n0 : 0 ≤ ∫ x in Q, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) main 2
  rwa [mul_pow, Real.sq_sqrt n0, Real.sq_sqrt (en_nn _ _), inv_pow] at this
end FHE
#print axioms FHE.sob_poin
