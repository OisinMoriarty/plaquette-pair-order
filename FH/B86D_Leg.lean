/-
FH.B86D_Leg. The first derivatives in a finite set of coordinates, as a seminorm with values in [0,∞]. Product, sum,
exponential, reciprocal and integral. No integrability is needed: every bound is an upper bound by a lower integral.
-/
import FH.W13_Torus
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86D
open Classical FH.W13 FH.W13.Slot
open FH.C86Z (sumJ intJ expJ invJ ratioJ)

variable {α : Type} [Fintype α]

/-- the slot with one leg -/
def leg1 (s : Fin 4) (e : α) : Slot α := Function.update vacant s (some e)

theorem leg1_ne (s : Fin 4) (e : α) : leg1 s e ≠ vacant := fun h => by
  have := congrFun h s
  simp [leg1, vacant] at this

/-- **the seminorm** -/
def leg (S : Finset α) (A : Jet α) : ℝ≥0∞ := ∑ s : Fin 4, ∑ e ∈ S, ‖A (leg1 s e)‖ₑ
/-- size of the constant term -/
def ze (A : Jet α) : ℝ≥0∞ := ‖A vacant‖ₑ

variable {S : Finset α} {A B : Jet α}

theorem mul_one_cf (A B : Jet α) (s : Fin 4) (e : α) :
    (A*B) (leg1 s e) = A vacant * B (leg1 s e) + A (leg1 s e) * B vacant := by
  have key : ∀ u v : Slot α, (Slot.sep u v ∧ Slot.merge u v = leg1 s e) ↔
      (u = vacant ∧ v = leg1 s e) ∨ (u = leg1 s e ∧ v = vacant) := by
    intro u v
    constructor
    · rintro ⟨h1,h2⟩
      have off : ∀ i, i ≠ s → u i = none ∧ v i = none := fun i hi => by
        have := congrFun h2 i
        rw [leg1, Function.update_of_ne hi] at this
        exact merge_none.1 this
      have at' : Slot.merge u v s = some e := by rw [h2]; simp [leg1]
      rcases h1 s with h | h
      · have hu : u = vacant := funext fun i => by
          by_cases hi : i = s
          · rw [hi, h]; rfl
          · exact (off i hi).1
        left; refine ⟨hu,?_⟩
        rw [hu, merge_vacant] at h2; exact h2
      · have hv : v = vacant := funext fun i => by
          by_cases hi : i = s
          · rw [hi, h]; rfl
          · exact (off i hi).2
        right; refine ⟨?_,hv⟩
        rw [merged h1, hv, merge_vacant] at h2; exact h2
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨sep_vacant _, merge_vacant _⟩
      · have : Slot.sep (leg1 s e) (vacant : Slot α) := (sep_comm _ _).1 (sep_vacant _)
        exact ⟨this, by rw [merged this, merge_vacant]⟩
  rw [Jet.prod_cf]
  simp only [key]
  have h0 := (leg1_ne s e)
  have e1 : ∀ u v : Slot α, (if (u = vacant ∧ v = leg1 s e) ∨ (u = leg1 s e ∧ v = vacant) then A u * B v else 0) =
      (if u = vacant then (if v = leg1 s e then A u * B v else 0) else 0) +
      (if u = leg1 s e then (if v = vacant then A u * B v else 0) else 0) := by
    intro u v
    by_cases a1 : u = vacant
    · have : u ≠ leg1 s e := fun h => h0 (h ▸ a1)
      by_cases a2 : v = leg1 s e <;> simp [a1, a2, h0.symm]
    · by_cases a3 : u = leg1 s e <;> by_cases a4 : v = vacant <;> simp [a1, a3, a4, h0]
  simp only [e1, Finset.sum_add_distrib]
  simp

theorem ze_mul : ze (A*B) = ze A * ze B := by unfold ze; rw [Jet.constant_mul, enorm_mul]

theorem leg_mul : leg S (A*B) ≤ ze A * leg S B + leg S A * ze B := by
  unfold leg ze
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_one_cf]
  exact (enorm_add_le _ _).trans (by rw [enorm_mul, enorm_mul])

@[simp] theorem leg_zero : leg S (0 : Jet α) = 0 := by simp [leg]
@[simp] theorem ze_zero : ze (0 : Jet α) = 0 := by simp [ze]
@[simp] theorem leg_base (z : ℂ) : leg S (Jet.base z) = 0 := by simp [leg, leg1_ne]
@[simp] theorem ze_base (z : ℂ) : ze (Jet.base z : Jet α) = ‖z‖ₑ := by simp [ze]
@[simp] theorem leg_one : leg S (1 : Jet α) = 0 := leg_base 1
@[simp] theorem ze_one : ze (1 : Jet α) = 1 := by rw [show (1 : Jet α) = Jet.base 1 from rfl, ze_base]; simp
theorem leg_neg : leg S (-A) = leg S A := by simp [leg]
theorem ze_neg : ze (-A) = ze A := by simp [ze]

theorem leg_add : leg S (A+B) ≤ leg S A + leg S B := by
  unfold leg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => enorm_add_le _ _

theorem leg_finset {ι : Type*} (T : Finset ι) (f : ι → Jet α) : leg S (∑ i ∈ T, f i) ≤ ∑ i ∈ T, leg S (f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact leg_add.trans (add_le_add_left ih _)

theorem ze_finset {ι : Type*} (T : Finset ι) (f : ι → Jet α) : ze (∑ i ∈ T, f i) ≤ ∑ i ∈ T, ze (f i) := by
  unfold ze; rw [Jet.sum_cf]; exact enorm_sum_le _ _

theorem leg_base_mul (z : ℂ) : leg S (Jet.base z * A) = ‖z‖ₑ * leg S A := by
  simp [leg, Jet.base_mul, enorm_mul, Finset.mul_sum]

theorem ze_prod {ι : Type*} (T : Finset ι) (f : ι → Jet α) : ze (∏ i ∈ T, f i) = ∏ i ∈ T, ze (f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ze_mul, ih]

/-- the derivative hits one factor -/
theorem leg_prod {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → Jet α) :
    leg S (∏ i ∈ T, f i) ≤ ∑ i ∈ T, leg S (f i) * ∏ k ∈ T.erase i, ze (f k) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
    refine leg_mul.trans ?_
    rw [ze_prod, add_comm]
    refine add_le_add_left ((mul_le_mul_left' ih _).trans ?_) _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hki : i ≠ k := fun h => hi (h ▸ hk)
    rw [Finset.erase_insert_of_ne hki, Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
    exact le_of_eq (by ring)

theorem leg_sumJ {ι : Type*} (f : ι → Jet α) : leg S (sumJ f) ≤ ∑' i, leg S (f i) := by
  unfold leg sumJ
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact Finset.sum_le_sum fun e _ => enorm_tsum_le_tsum_enorm

theorem sum_lint {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ∑ i ∈ T, ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑ i ∈ T, f i ω ∂μ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_left ih _).trans (le_lintegral_add _ _)

theorem leg_intJ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Jet α) {g : Ω → ℝ≥0∞}
    (h : ∀ᵐ ω ∂μ, leg S (f ω) ≤ g ω) : leg S (intJ μ f) ≤ ∫⁻ ω, g ω ∂μ := by
  refine le_trans ?_ (lintegral_mono_ae h)
  unfold leg intJ
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (sum_lint μ _ _)
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (sum_lint μ _ _)
  exact enorm_integral_le_lintegral_enorm _

theorem ze_intJ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Jet α) {g : Ω → ℝ≥0∞}
    (h : ∀ᵐ ω ∂μ, ze (f ω) ≤ g ω) : ze (intJ μ f) ≤ ∫⁻ ω, g ω ∂μ :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae h)

/-! ### exponential and reciprocal -/
theorem pow_one_cf {X : Jet α} (h : X vacant = 0) (s : Fin 4) (e : α) : ∀ n : ℕ, (X^(n+2)) (leg1 s e) = 0 := by
  intro n
  rw [pow_succ, mul_one_cf, h, mul_zero, add_zero]
  have : (X^(n+1)) vacant = 0 := by rw [pow_succ, Jet.constant_mul, h, mul_zero]
  rw [this, zero_mul]

theorem exp_one_cf (A : Jet α) (s : Fin 4) (e : α) : expJ A (leg1 s e) = Complex.exp (A vacant) * A (leg1 s e) := by
  rw [Jet.exp_eq]
  have hp := Jet.part_vacant A
  have e1 : ∀ (n : ℕ) (X : Jet α) (u : Slot α), ((n : Jet α) * X) u = n * X u := by
    intro n X u
    have : (n : Jet α) = Jet.base (n:ℂ) := (map_natCast (Jet.scalar (α := α)) n).symm
    rw [this, Jet.base_mul]
  have h2 := pow_one_cf hp s e 0
  have h3 := pow_one_cf hp s e 1
  have h4 := pow_one_cf hp s e 2
  have hl : (24 : Jet α) (leg1 s e) = 0 := by
    have : (24 : Jet α) = Jet.base (24:ℂ) := by
      have := map_natCast (Jet.scalar (α := α)) 24
      exact_mod_cast this.symm
    rw [this, Jet.base_cf, if_neg (leg1_ne s e)]
  have t : ∀ X : Jet α, (24 * X) (leg1 s e) = 24 * X (leg1 s e) ∧ (12 * X) (leg1 s e) = 12 * X (leg1 s e) ∧
      (4 * X) (leg1 s e) = 4 * X (leg1 s e) := fun X => ⟨by exact_mod_cast e1 24 X _, by exact_mod_cast e1 12 X _, by exact_mod_cast e1 4 X _⟩
  unfold Jet.expJ Jet.taylor Jet.numerator
  change (Jet.base (Complex.exp (A vacant)) * (Jet.base ((24:ℂ)⁻¹) * (24 + 24*Jet.part A + 12*Jet.part A^2 + 4*Jet.part A^3 + Jet.part A^4) : Jet α) : Jet α) (leg1 s e) = _
  rw [Jet.base_mul, Jet.base_mul]
  simp only [Jet.add_cf, t, hl]
  norm_num at h2 h3 h4 ⊢
  rw [h2, h3, h4, Jet.part_cf (leg1_ne s e)]
  ring

theorem leg_exp : leg S (expJ A) = ‖Complex.exp (A vacant)‖ₑ * leg S A := by
  simp only [leg, exp_one_cf, enorm_mul, Finset.mul_sum]
theorem ze_exp : ze (expJ A) = ‖Complex.exp (A vacant)‖ₑ := by
  unfold ze; congr 1; exact FH.C86Z.zero_expJ A

/-- 1 - exp(-A) -/
theorem leg_res : leg S (1 - expJ (-A)) = ‖Complex.exp (-(A vacant))‖ₑ * leg S A := by
  have : (1 - expJ (-A)) = 1 + -expJ (-A) := sub_eq_add_neg _ _
  have h : ∀ s e, (1 - expJ (-A)) (leg1 s e) = Complex.exp (-(A vacant)) * A (leg1 s e) := by
    intro s e
    rw [Jet.sub_cf, exp_one_cf, Jet.one_cf, if_neg (leg1_ne s e), Jet.neg_cf, Jet.neg_cf]; ring
  simp only [leg, h, enorm_mul, Finset.mul_sum]

theorem inv_one_cf {D : Jet α} (h : D vacant ≠ 0) (s : Fin 4) (e : α) :
    invJ D (leg1 s e) = -(D vacant)⁻¹ * D (leg1 s e) * (D vacant)⁻¹ := by
  have h1 := congrFun (FH.C86Z.invJ_mul (A := D) h) (leg1 s e)
  have h0 := congrArg Jet.zeroProbe (FH.C86Z.invJ_mul (A := D) h)
  rw [map_mul, map_one] at h0
  have h0 : invJ D vacant * D vacant = 1 := h0
  have h2 : (invJ D * D) (leg1 s e) = 0 := by rw [h1, Jet.one_cf, if_neg (leg1_ne s e)]
  rw [mul_one_cf] at h2
  have h3 : invJ D vacant = (D vacant)⁻¹ := eq_inv_of_mul_eq_one_left h0
  rw [h3] at h2
  field_simp at h2 ⊢
  linear_combination h2

theorem ze_inv {D : Jet α} (h : D vacant ≠ 0) : ze (invJ D) = (ze D)⁻¹ := by
  have h0 := congrArg Jet.zeroProbe (FH.C86Z.invJ_mul (A := D) h)
  rw [map_mul, map_one] at h0
  have h0 : invJ D vacant * D vacant = 1 := h0
  unfold ze
  rw [eq_inv_of_mul_eq_one_left h0, enorm_inv h]

/-- **the quotient rule** -/
theorem leg_ratio (ad : Prop) (N D : Jet α) (h : ad → D vacant ≠ 0) :
    leg S (ratioJ ad N D) ≤ if ad then leg S N * (ze D)⁻¹ + ze N * (leg S D * (ze D)⁻¹ * (ze D)⁻¹) else 0 := by
  unfold ratioJ
  split_ifs with ha
  · have hD := h ha
    refine leg_mul.trans ?_
    rw [add_comm, ze_inv hD]
    refine add_le_add_left (mul_le_mul_left' (le_of_eq ?_) _) _
    simp only [leg, inv_one_cf hD, enorm_mul, enorm_neg, enorm_inv hD, ze, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm (‖D vacant‖ₑ)⁻¹]
  · simp

theorem ze_ratio (ad : Prop) (N D : Jet α) (h : ad → D vacant ≠ 0) :
    ze (ratioJ ad N D) = if ad then ze N * (ze D)⁻¹ else 0 := by
  unfold ratioJ
  split_ifs with ha
  · rw [ze_mul, ze_inv (h ha)]
  · simp

theorem leg_exclude {M : FH.C.PM} {L : FH.C.Label M 0} (R : ℝ) (G : FH.C.ML M) (A : Jet α) :
    leg S (FH.C86Z.excludeJ L R G A) ≤ leg S A := by
  unfold FH.C86Z.excludeJ
  split_ifs
  · simp
  · exact le_rfl

theorem leg_real (S : Finset α) (A : Jet α) :
    leg S A = ENNReal.ofReal (∑ s : Fin 4, ∑ e ∈ S, ‖A (leg1 s e)‖) := by
  unfold leg
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact Finset.sum_congr rfl fun e _ => (ofReal_norm_eq_enorm _).symm

theorem leg_sub_mass (S : Finset α) (A : Jet α) : leg S A ≤ ENNReal.ofReal A.mass := by
  rw [leg_real]
  refine ENNReal.ofReal_le_ofReal ?_
  have inj : Set.InjOn (fun p : Fin 4 × α => leg1 p.1 p.2) ((Finset.univ ×ˢ S : Finset (Fin 4 × α)) : Set _) := by
    rintro ⟨s,e⟩ _ ⟨s',e'⟩ _ h
    have h : leg1 s e = leg1 s' e' := h
    have h1 : s = s' := by
      by_contra hn
      have := congrFun h s
      simp [leg1, Function.update_of_ne hn, vacant] at this
    subst h1
    have := congrFun h s
    simp [leg1] at this
    rw [this]
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun u => ‖A u‖) inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

#print axioms leg_ratio
#print axioms leg_exp
#print axioms leg_intJ
#print axioms leg_sub_mass
end FH.B86D
