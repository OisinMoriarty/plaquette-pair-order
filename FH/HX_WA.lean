/-
FH.HX_WA: Lemma E.12, part 1: fields on a dyadic grid of `Q` whose `i`-th component is affine in `x_i` on each cell and is given by its values on the cell faces
(`RT n φ`); the integral against a gradient, the energy, refinement. No axioms, no `sorry`.
-/
import FH.ER_Sob
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE
abbrev Cx (n : ℕ) := Fin 3 → Fin (2 ^ n)

/-! ## the insertion of a coordinate -/
lemma ins_eq (i : Fin 3) (t : ℝ) (p : P2) : (Fin.insertNth (α := fun _ => ℝ) i t p : V) = (Fin.insertNth (α := fun _ => ℝ) i 0 p : V) + t • (Pi.single i 1 : V) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add]
  · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succAbove_ne i j), smul_zero, add_zero]
lemma ins_deriv {f : V → ℝ} (hf : Smooth f) (i : Fin 3) (p : P2) (t : ℝ) : HasDerivAt (fun t => f (Fin.insertNth (α := fun _ => ℝ) i t p)) (grad f (Fin.insertNth (α := fun _ => ℝ) i t p) i) t := by
  have h1 : HasDerivAt (fun t : ℝ => (Fin.insertNth (α := fun _ => ℝ) i t p : V)) (Pi.single i 1 : V) t := by
    rw [show (fun t : ℝ => (Fin.insertNth (α := fun _ => ℝ) i t p : V)) = fun t => (Fin.insertNth (α := fun _ => ℝ) i 0 p : V) + t • (Pi.single i 1 : V) from funext fun t => ins_eq i t p]
    have := ((hasDerivAt_id t).smul_const (Pi.single i 1 : V)).const_add (Fin.insertNth (α := fun _ => ℝ) i 0 p : V)
    rw [one_smul] at this; exact this
  have h2 := (hf.differentiable (by simp)) (Fin.insertNth (α := fun _ => ℝ) i t p)
  exact h2.hasFDerivAt.comp_hasDerivAt t h1
lemma ins_c (i : Fin 3) : Continuous fun z : ℝ × P2 => (Fin.insertNth (α := fun _ => ℝ) i z.1 z.2 : V) := by
  refine continuous_pi fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · simpa using continuous_fst
  · simpa using (continuous_apply j).comp continuous_snd

/-! ## cells -/
def hc (n : ℕ) (k : Fin 3 → ℕ) : Set V := {x | ∀ i, ((k i : ℕ) : ℝ) / 2 ^ n ≤ x i ∧ x i < ((k i : ℝ) + 1) / 2 ^ n}
def oc (n : ℕ) (k : Fin 3 → ℕ) : Set V := {x | ∀ i, ((k i : ℕ) : ℝ) / 2 ^ n < x i ∧ x i < ((k i : ℝ) + 1) / 2 ^ n}
def ti (n : ℕ) (q : Fin 2 → ℕ) : Set P2 := {p | ∀ i, ((q i : ℕ) : ℝ) / 2 ^ n ≤ p i ∧ p i < ((q i : ℝ) + 1) / 2 ^ n}
lemma oc_pi (n k) : oc n k = Set.univ.pi fun i => Set.Ioo ((k i : ℝ) / 2 ^ n) (((k i : ℝ) + 1) / 2 ^ n) := by ext x; simp [oc, Set.mem_pi]
lemma hc_pi (n k) : hc n k = Set.univ.pi fun i => Set.Ico ((k i : ℝ) / 2 ^ n) (((k i : ℝ) + 1) / 2 ^ n) := by ext x; simp [hc, Set.mem_pi]
lemma cell_oc (n) (k : Cx n) : cell n k = oc n fun i => k i := rfl
lemma meas_oc (n k) : MeasurableSet (oc n k) := by rw [oc_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
lemma meas_hc (n k) : MeasurableSet (hc n k) := by rw [hc_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma oc_hc (n k) : oc n k =ᵐ[volume] hc n k := by
  rw [oc_pi, hc_pi]; exact (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)).trans (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume)).symm
lemma vol_oc (n k) : volume (oc n k) = er ((8:ℝ) ^ n)⁻¹ := by
  rw [oc_pi, Real.volume_pi_Ioo]
  have : ∀ i, ((k i : ℝ) + 1) / 2 ^ n - (k i : ℝ) / 2 ^ n = ((2:ℝ) ^ n)⁻¹ := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold er; rw [← ENNReal.ofReal_pow (by positivity)]; congr 1
  rw [← inv_pow, ← inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
lemma hc_Icc (n k) : hc n k ⊆ Set.Icc (fun i => (k i : ℝ) / 2 ^ n) (fun i => ((k i : ℝ) + 1) / 2 ^ n) := fun x hx => ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩
lemma int_hc {f : V → ℝ} (hf : Continuous f) (n k) : IntegrableOn f (hc n k) := (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hc_Icc n k)
lemma ti_Icc (n q) : ti n q ⊆ Set.Icc (fun i => (q i : ℝ) / 2 ^ n) (fun i => ((q i : ℝ) + 1) / 2 ^ n) := fun x hx => ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩
lemma int_ti {f : P2 → ℝ} (hf : Continuous f) (n q) : IntegrableOn f (ti n q) := (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (ti_Icc n q)
/-- `∫` over a tile of the face `x_i = c` -/
def fi (f : V → ℝ) (n : ℕ) (i : Fin 3) (c : ℝ) (q : Fin 2 → ℕ) : ℝ := ∫ p in ti n q, f (Fin.insertNth (α := fun _ => ℝ) i c p)
/-- Fubini on a cell -/
lemma fub {F : V → ℝ} (hF : Continuous F) (n k) (i : Fin 3) : ∫ x in hc n k, F x = ∫ p in ti n (fun j => k (i.succAbove j)), ∫ t in ((k i : ℝ) / 2 ^ n)..(((k i : ℝ) + 1) / 2 ^ n), F (Fin.insertNth (α := fun _ => ℝ) i t p) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have ps : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ⁻¹' (hc n k) = Set.Ico ((k i : ℝ) / 2 ^ n) (((k i : ℝ) + 1) / 2 ^ n) ×ˢ ti n (fun j => k (i.succAbove j)) := by
    ext ⟨t, p⟩
    show (∀ j, _ ≤ (Fin.insertNth (α := fun _ => ℝ) i t p : V) j ∧ (Fin.insertNth (α := fun _ => ℝ) i t p : V) j < _) ↔ _
    rw [Fin.forall_iff_succAbove i]; simp [ti]
  rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), ps]
  have hc2 : Continuous fun z : ℝ × P2 => F (Fin.insertNth (α := fun _ => ℝ) i z.1 z.2) := hF.comp (ins_c i)
  have hi : IntegrableOn (fun z : ℝ × P2 => F (Fin.insertNth (α := fun _ => ℝ) i z.1 z.2)) (Set.Ico ((k i : ℝ) / 2 ^ n) (((k i : ℝ) + 1) / 2 ^ n) ×ˢ ti n (fun j => k (i.succAbove j))) :=
    (hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ico_subset_Icc_self (ti_Icc _ _))
  have le : (k i : ℝ) / 2 ^ n ≤ ((k i : ℝ) + 1) / 2 ^ n := by gcongr; linarith
  refine Eq.trans ?_ (setIntegral_congr_fun (by
    have : ti n (fun j => k (i.succAbove j)) = Set.univ.pi fun j => Set.Ico ((k (i.succAbove j) : ℝ) / 2 ^ n) (((k (i.succAbove j) : ℝ) + 1) / 2 ^ n) := by ext x; simp [ti, Set.mem_pi]
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun p _ => by
      rw [intervalIntegral.integral_of_le le, ← setIntegral_congr_set Ico_ae_eq_Ioc])
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm _ hi
/-- integration by parts on a cell -/
lemma cell_ibp {f : V → ℝ} (hf : Smooth f) (n k) (i : Fin 3) (A B : ℝ) : ∫ x in oc n k, (A + B * x i) * grad f x i =
    (A + B * (((k i : ℝ) + 1) / 2 ^ n)) * fi f n i (((k i : ℝ) + 1) / 2 ^ n) (fun j => k (i.succAbove j)) - (A + B * ((k i : ℝ) / 2 ^ n)) * fi f n i ((k i : ℝ) / 2 ^ n) (fun j => k (i.succAbove j)) - B * ∫ x in oc n k, f x := by
  have fc := hf.continuous
  have gc := grad_cont hf i
  rw [setIntegral_congr_set (oc_hc n k), setIntegral_congr_set (oc_hc n k), fub (by fun_prop) n k i, fub fc n k i]
  have in1 : ∀ p : P2, ∫ t in ((k i : ℝ) / 2 ^ n)..(((k i : ℝ) + 1) / 2 ^ n), (A + B * (Fin.insertNth (α := fun _ => ℝ) i t p : V) i) * grad f (Fin.insertNth (α := fun _ => ℝ) i t p) i =
      (A + B * (((k i : ℝ) + 1) / 2 ^ n)) * f (Fin.insertNth (α := fun _ => ℝ) i (((k i : ℝ) + 1) / 2 ^ n) p) - (A + B * ((k i : ℝ) / 2 ^ n)) * f (Fin.insertNth (α := fun _ => ℝ) i ((k i : ℝ) / 2 ^ n) p) -
        B * ∫ t in ((k i : ℝ) / 2 ^ n)..(((k i : ℝ) + 1) / 2 ^ n), f (Fin.insertNth (α := fun _ => ℝ) i t p) := fun p => by
    have cc : Continuous fun t : ℝ => (Fin.insertNth (α := fun _ => ℝ) i t p : V) := (ins_c i).comp (continuous_id.prodMk continuous_const)
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (k i : ℝ) / 2 ^ n) (b := ((k i : ℝ) + 1) / 2 ^ n) (u := fun t => A + B * t) (u' := fun _ => B) (v := fun t => f (Fin.insertNth (α := fun _ => ℝ) i t p))
      (v' := fun t => grad f (Fin.insertNth (α := fun _ => ℝ) i t p) i) (fun t _ => by simpa using ((hasDerivAt_id t).const_mul B).const_add A) (fun t _ => ins_deriv hf i p t) (continuous_const.intervalIntegrable _ _) ((gc.comp cc).intervalIntegrable _ _)
    simp only [Fin.insertNth_apply_same]
    rw [this, intervalIntegral.integral_const_mul]
  simp only [in1]
  have c1 : ∀ c : ℝ, Continuous fun p : P2 => f (Fin.insertNth (α := fun _ => ℝ) i c p) := fun c => fc.comp ((ins_c i).comp (continuous_const.prodMk continuous_id))
  have c2 : Continuous fun p : P2 => ∫ t in ((k i : ℝ) / 2 ^ n)..(((k i : ℝ) + 1) / 2 ^ n), f (Fin.insertNth (α := fun _ => ℝ) i t p) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun p t => f (Fin.insertNth (α := fun _ => ℝ) i t p)) (fc.comp ((ins_c i).comp (continuous_snd.prodMk continuous_fst))) _ _
  have g1 : ∀ c a : ℝ, IntegrableOn (fun p : P2 => a * f (Fin.insertNth (α := fun _ => ℝ) i c p)) (ti n fun j => k (i.succAbove j)) := fun c a => (int_ti (c1 c) _ _).const_mul a
  have g2 : IntegrableOn (fun p : P2 => B * ∫ t in ((k i : ℝ) / 2 ^ n)..(((k i : ℝ) + 1) / 2 ^ n), f (Fin.insertNth (α := fun _ => ℝ) i t p)) (ti n fun j => k (i.succAbove j)) := (int_ti c2 _ _).const_mul B
  refine (integral_sub ((g1 _ _).sub (g1 _ _)) g2).trans ?_
  congr 1
  · refine (integral_sub (g1 _ _) (g1 _ _)).trans ?_
    rw [integral_const_mul, integral_const_mul]; rfl
  · rw [integral_const_mul]

/-! ## piecewise fields -/
lemma oc_disj {n : ℕ} {k k' : Fin 3 → ℕ} {x : V} (h : x ∈ oc n k) (h' : x ∈ oc n k') : k = k' := by
  have p : (0:ℝ) < 2 ^ n := by positivity
  funext i
  obtain ⟨a, b⟩ := h i; obtain ⟨c, d⟩ := h' i
  have e1 : (k i : ℝ) < k' i + 1 := by have := a.trans d; rwa [div_lt_div_iff_of_pos_right p] at this
  have e2 : (k' i : ℝ) < k i + 1 := by have := c.trans b; rwa [div_lt_div_iff_of_pos_right p] at this
  have e1' : k i < k' i + 1 := by exact_mod_cast e1
  have e2' : k' i < k i + 1 := by exact_mod_cast e2
  omega
lemma cell_disj {n : ℕ} {k k' : Cx n} {x : V} (h : x ∈ cell n k) (h' : x ∈ cell n k') : k = k' := by
  have := oc_disj (n := n) h h'; funext i; exact Fin.ext (congrFun this i)
lemma cell_Q (n) (k : Cx n) : cell n k ⊆ Q := fun x hx i => by
  obtain ⟨a, b⟩ := hx i
  have p : (0:ℝ) < 2 ^ n := by positivity
  have : ((k i : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast (k i).2
  exact ⟨lt_of_le_of_lt (by positivity) a, b.trans_le ((div_le_one p).2 this)⟩
/-- almost every point of `Q` lies in an open cell -/
lemma Q_cells (n : ℕ) : Q =ᵐ[volume] ⋃ k : Cx n, cell n k := by
  have pn : (0:ℝ) < 2 ^ n := by positivity
  have h : ∀ᵐ x : V, ∀ (i : Fin 3) (m : ℕ), x i ≠ (m : ℝ) / 2 ^ n := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro m
    have := Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) i ((m : ℝ) / 2 ^ n)
    exact this
  filter_upwards [h] with x hx
  refine propext ⟨fun hQ => ?_, fun hU => ?_⟩
  · have fl : ∀ i, ⌊2 ^ n * x i⌋₊ < 2 ^ n := fun i => by
      have : 2 ^ n * x i < 2 ^ n := mul_lt_of_lt_one_right pn (hQ i).2
      have h0 : 0 ≤ 2 ^ n * x i := mul_nonneg pn.le (hQ i).1.le
      rw [Nat.floor_lt h0]; exact_mod_cast this
    refine Set.mem_iUnion.mpr ⟨fun i => ⟨⌊2 ^ n * x i⌋₊, fl i⟩, fun i => ?_⟩
    have h0 : 0 ≤ 2 ^ n * x i := mul_nonneg pn.le (hQ i).1.le
    have a := Nat.floor_le h0; have b := Nat.lt_floor_add_one (2 ^ n * x i)
    refine ⟨lt_of_le_of_ne ?_ (hx i _).symm, ?_⟩
    · rw [div_le_iff₀ pn]; linarith
    · rw [lt_div_iff₀ pn]; linarith
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU; exact cell_Q n k hk
lemma int_Q {g : V → ℝ} (hg : IntegrableOn g Q) (n : ℕ) : ∫ x in Q, g x = ∑ k : Cx n, ∫ x in cell n k, g x := by
  rw [setIntegral_congr_set (Q_cells n)]
  exact integral_iUnion_fintype (fun k => meas_oc n _) (fun k k' h => Set.disjoint_left.2 fun x hx hx' => h (cell_disj hx hx')) fun k => hg.mono_set (cell_Q n k)
/-- component `i` is `A + B x_i` on each open cell, zero elsewhere -/
def PW (n : ℕ) (A B : (Fin 3 → ℕ) → Fin 3 → ℝ) : V → V := fun x i => ∑ k : Cx n, (cell n k).indicator (fun x => A (fun j => k j) i + B (fun j => k j) i * x i) x
lemma PW_in {n A B} {k : Cx n} {x : V} (h : x ∈ cell n k) (i : Fin 3) : PW n A B x i = A (fun j => k j) i + B (fun j => k j) i * x i := by
  unfold PW
  rw [Finset.sum_eq_single k (fun k' _ hk => Set.indicator_of_notMem (fun h' => hk (cell_disj h' h)) _) (fun h => absurd (Finset.mem_univ _) h), Set.indicator_of_mem h]
lemma PW_out {n A B} {x : V} (h : ∀ k : Cx n, x ∉ cell n k) : PW n A B x = 0 := by
  funext i; exact Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (h k) _
lemma PW_meas (n A B) : Measurable (PW n A B) := by
  refine measurable_pi_lambda _ fun i => Finset.measurable_fun_sum _ fun k _ => ?_
  exact ((measurable_const.add ((measurable_pi_apply i).const_mul _))).indicator (meas_oc n _)
/-- the field with the face values `φ i k` (lower face `⊥ e_i` of the cell `k`) -/
def up (k : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ := Function.update k i (k i + 1)
def RT (n : ℕ) (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) : V → V := PW n (fun k i => φ i k - (φ i (up k i) - φ i k) * k i) fun k i => 2 ^ n * (φ i (up k i) - φ i k)
lemma RT_in {n φ} {k : Cx n} {x : V} (h : x ∈ cell n k) (i : Fin 3) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ RT n φ x i = (1 - t) * φ i (fun j => k j) + t * φ i (up (fun j => k j) i) := by
  have pn : (0:ℝ) < 2 ^ n := by positivity
  obtain ⟨a, b⟩ := h i
  rw [div_lt_iff₀ pn] at a; rw [lt_div_iff₀ pn] at b
  refine ⟨2 ^ n * x i - (k i : ℕ), by linarith, by linarith, ?_⟩
  unfold RT; rw [PW_in h]; ring
lemma RT_lin (n φ φ') (c : ℝ) (x : V) : RT n (fun i k => c * φ i k + φ' i k) x = c • RT n φ x + RT n φ' x := by
  by_cases h : ∃ k : Cx n, x ∈ cell n k
  · obtain ⟨k, h⟩ := h; funext i; simp only [RT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PW_in h]; ring
  · push_neg at h; unfold RT; rw [PW_out h, PW_out h, PW_out h]; simp
/-- energy in terms of the face values -/
lemma RT_sq {n φ} {k : Cx n} {x : V} (h : x ∈ cell n k) : sq (RT n φ x) ≤ ∑ i, (φ i (fun j => k j) ^ 2 + φ i (up (fun j => k j) i) ^ 2) := by
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨t, t0, t1, e⟩ := RT_in (φ := φ) h i
  rw [e]
  nlinarith [mul_nonneg t0 (sub_nonneg.2 t1), sq_nonneg (φ i (fun j => k j) - φ i (up (fun j => k j) i)), sq_nonneg (φ i fun j => k j), sq_nonneg (φ i (up (fun j => k j) i)),
    mul_nonneg t0 (sq_nonneg (φ i fun j => k j)), mul_nonneg (sub_nonneg.2 t1) (sq_nonneg (φ i (up (fun j => k j) i))), mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sq_nonneg (φ i (fun j => k j) - φ i (up (fun j => k j) i)))]
lemma RT_bdd (n φ) : Bdd (RT n φ) := by
  refine ⟨PW_meas _ _ _, Real.sqrt (∑ k : Cx n, ∑ i, (φ i (fun j => k j) ^ 2 + φ i (up (fun j => k j) i) ^ 2)), fun x => ?_⟩
  refine Real.sqrt_le_sqrt ?_
  by_cases h : ∃ k : Cx n, x ∈ cell n k
  · obtain ⟨k, h⟩ := h
    exact (RT_sq h).trans (Finset.single_le_sum (f := fun k : Cx n => ∑ i, (φ i (fun j => k j) ^ 2 + φ i (up (fun j => k j) i) ^ 2)) (fun k _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ k))
  · push_neg at h; unfold RT; rw [PW_out h]
    have : sq (0 : V) = 0 := by simp [sq]
    rw [this]; exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => by positivity
lemma Bdd.L2 {U : V → V} (h : Bdd U) : L2v Q U := by
  obtain ⟨m, M, hM⟩ := h
  refine ⟨m, (setLIntegral_mono' (g := fun _ => er (M ^ 2)) meas_Q fun x _ => ?_).trans_lt ?_⟩
  · refine ENNReal.ofReal_le_ofReal ?_
    have := hM x; unfold nE at this
    have h0 : 0 ≤ sq (U x) := sq_nn _
    calc sq (U x) = Real.sqrt (sq (U x)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volQ_lt
set_option maxHeartbeats 2000000 in
lemma RT_en (n φ) : en Q (RT n φ) ≤ ((8:ℝ) ^ n)⁻¹ * ∑ k : Cx n, ∑ i, (φ i (fun j => k j) ^ 2 + φ i (up (fun j => k j) i) ^ 2) := by
  have hL := (RT_bdd n φ).L2
  unfold en
  rw [int_Q hL.isq n, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have v : volume.real (cell n k) = ((8:ℝ) ^ n)⁻¹ := by rw [Measure.real, cell_oc, vol_oc]; unfold er; rw [ENNReal.toReal_ofReal (by positivity)]
  have fin : volume (cell n k) ≠ ⊤ := by rw [cell_oc, vol_oc]; exact ENNReal.ofReal_ne_top
  have st : ∫ x in cell n k, sq (RT n φ x) ≤ ∫ x in cell n k, ∑ i, (φ i (fun j => k j) ^ 2 + φ i (up (fun j => k j) i) ^ 2) := by
    refine setIntegral_mono_on (hL.isq.mono_set (cell_Q n k)) (integrableOn_const fin) (meas_oc n _) fun x hx => RT_sq hx
  calc _ ≤ _ := st
    _ = _ := by rw [setIntegral_const, smul_eq_mul, v]
set_option maxHeartbeats 2000000 in
/-- the integral against a gradient -/
lemma RT_ip {n φ} {f : V → ℝ} (hf : Smooth f) (hd : ∀ k : Cx n, ∑ i, (φ i (up (fun j => k j) i) - φ i (fun j => k j)) = 0) : ip Q (RT n φ) (grad f) =
    ∑ i, ∑ k : Cx n, (φ i (up (fun j => k j) i) * fi f n i ((((k i : ℕ) + 1 : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j)) - φ i (fun j => k j) * fi f n i (((k i : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j))) := by
  have hL := (RT_bdd n φ).L2
  unfold ip
  rw [int_Q (hL.dot (L2v_cont (grad_cont' hf))) n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have pn : (0:ℝ) < 2 ^ n := by positivity
  have io : ∀ {F : V → ℝ}, Continuous F → IntegrableOn F (oc n fun j => k j) := fun hF => (int_hc hF n _).mono_set fun x hx i => ⟨(hx i).1.le, (hx i).2⟩
  have e1 : ∫ x in cell n k, dot (RT n φ x) (grad f x) = ∫ x in oc n (fun j => k j), ∑ i, ((φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ)) + 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * x i) * grad f x i :=
    setIntegral_congr_fun (meas_oc n _) fun x hx => Finset.sum_congr rfl fun i _ => by unfold RT; rw [PW_in hx]
  rw [e1, integral_finset_sum _ fun i _ => io (by have := grad_cont hf i; fun_prop)]
  simp only [cell_ibp hf]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hd k, mul_zero, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a1 : φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ) + 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n) = φ i (up (fun j => k j) i) := by field_simp; ring
  have a2 : φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ) + 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (((k i : ℕ) : ℝ) / 2 ^ n) = φ i (fun j => k j) := by field_simp; ring
  rw [a1, a2]; push_cast; rfl
set_option maxHeartbeats 2000000 in
/-- telescoping: only the boundary values remain -/
theorem RT_tel {n : ℕ} {φ : Fin 3 → (Fin 3 → ℕ) → ℝ} (f : V → ℝ) {r : Dy n → ℝ}
    (hr : ∀ P : Dy n, sg P.1.2 * φ P.1.1 (Fin.insertNth (α := fun _ => ℕ) P.1.1 (if P.1.2 then 2 ^ n else 0) fun j => (P.2 j : ℕ)) = r P) :
    ∑ i, ∑ k : Cx n, (φ i (up (fun j => k j) i) * fi f n i ((((k i : ℕ) + 1 : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j)) - φ i (fun j => k j) * fi f n i (((k i : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j))) = tcInt r f := by
  have L : ∀ i : Fin 3, ∑ k : Cx n, (φ i (up (fun j => k j) i) * fi f n i ((((k i : ℕ) + 1 : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j)) - φ i (fun j => k j) * fi f n i (((k i : ℕ) : ℝ) / 2 ^ n) (fun j => k (i.succAbove j))) =
      ∑ q : Fin 2 → Fin (2 ^ n), (r ((i, true), q) * tint f ((i, true), q) + r ((i, false), q) * tint f ((i, false), q)) := fun i => by
    rw [← (Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    let G : ℕ → ℝ := fun c => φ i (Fin.insertNth (α := fun _ => ℕ) i c fun j => (q j : ℕ)) * fi f n i ((c : ℝ) / 2 ^ n) fun j => q j
    have e1 : ∀ c : Fin (2 ^ n), (fun j => (((Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) j : Fin (2 ^ n)) : ℕ)) = (Fin.insertNth (α := fun _ => ℕ) i (c : ℕ) fun j => (q j : ℕ)) := fun c => by
      funext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩ <;> simp
    have e2 : ∀ c : ℕ, up (Fin.insertNth (α := fun _ => ℕ) i c fun j => (q j : ℕ)) i = (Fin.insertNth (α := fun _ => ℕ) i (c + 1) fun j => (q j : ℕ)) := fun c => by
      unfold up; funext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · simp
      · rw [Function.update_of_ne (Fin.succAbove_ne i j)]; simp
    have e3 : ∀ c : Fin (2 ^ n), (φ i (up (fun j => ((Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) j : ℕ)) i) * fi f n i (((((Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) i : ℕ) + 1 : ℕ) : ℝ) / 2 ^ n)
        (fun j => (Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) (i.succAbove j)) - φ i (fun j => ((Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) j : ℕ)) *
        fi f n i ((((Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) i : ℕ) : ℝ) / 2 ^ n) (fun j => (Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 ^ n)) i) (c, q) (i.succAbove j))) = G (c + 1) - G c := fun c => by
      rw [e1, e2]; simp [G]
    rw [Finset.sum_congr rfl fun c _ => e3 c, Fin.sum_univ_eq_sum_range (fun c => G (c + 1) - G c), Finset.sum_range_sub]
    have p1 := hr ((i, true), q); have p2 := hr ((i, false), q)
    simp only [sg, if_true] at p1 p2
    simp only [Bool.false_eq_true, if_false] at p2
    rw [← p1, ← p2]
    have t1 : tint f ((i, true), q) = fi f n i (((2 ^ n : ℕ) : ℝ) / 2 ^ n) fun j => q j := by
      have : ((2 ^ n : ℕ) : ℝ) / 2 ^ n = 1 := by push_cast; exact div_self (by positivity)
      rw [this]; rfl
    have t2 : tint f ((i, false), q) = fi f n i (((0 : ℕ) : ℝ) / 2 ^ n) fun j => q j := by rw [Nat.cast_zero, zero_div]; rfl
    rw [t1, t2]; simp only [G]; ring
  rw [Finset.sum_congr rfl fun i _ => L i]
  unfold tcInt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
theorem RT_tc {n φ} {f : V → ℝ} (hf : Smooth f) (hd : ∀ k : Cx n, ∑ i, (φ i (up (fun j => k j) i) - φ i (fun j => k j)) = 0) {r : Dy n → ℝ}
    (hr : ∀ P : Dy n, sg P.1.2 * φ P.1.1 (Fin.insertNth (α := fun _ => ℕ) P.1.1 (if P.1.2 then 2 ^ n else 0) fun j => (P.2 j : ℕ)) = r P) : ip Q (RT n φ) (grad f) = tcInt r f := (RT_ip hf hd).trans (RT_tel f hr)
end FHE
#print axioms FHE.RT_tc
#print axioms FHE.RT_en
