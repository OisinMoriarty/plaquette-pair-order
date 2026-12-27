/-
FH.W13_LocNorm. Weighted norms of jets, and the localized norm of v27 l. 2268 for a finite family U of readouts:
the sum over the event slots of the SUPREMUM over the readout u in U of the density coefficients at u.
A norm is a maximum of finitely many weighted l1 norms. Main facts: algebra norm, reciprocal, exponential, integral,
series. No constant depends on the size of U, of the alphabet, or on the number of event bins.

The density coordinates of all readouts are carried by ONE jet, with times indexed by U x T. The localized norm ignores
coefficients which mix two readouts; a second weight (1/|U| for each density leg) controls them, for summability only.
-/
import FH.W13_Bare
import FH.C86Z_Cov
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13
open Classical
open Slot

/-- weights of a jet norm -/
class Wt (α : Type) [Fintype α] where
  I : Type
  fin : Fintype I
  ne : Nonempty I
  w : I → Slot α → ℝ
  nn : ∀ i u, 0 ≤ w i u
  vac : ∀ i, w i vacant = 1
  pos : ∀ u, ∃ i, 0 < w i u
  mul : ∀ (A B : Jet α) (a b : ℝ), (∀ i, ∑ u, w i u * ‖A u‖ ≤ a) → (∀ i, ∑ u, w i u * ‖B u‖ ≤ b) →
    ∀ i, ∑ u, w i u * ‖(A*B) u‖ ≤ a * b
attribute [instance] Wt.fin Wt.ne

namespace Jet
variable {α : Type} [Fintype α] [ν : Wt α]

/-- one weighted l1 norm -/
def nw (i : ν.I) (A : Jet α) : ℝ := ∑ u, ν.w i u * ‖A u‖
/-- **the norm** -/
def nm (A : Jet α) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ν.I => nw i A

theorem nw_le (i : ν.I) (A : Jet α) : nw i A ≤ nm A :=
  Finset.le_sup' (fun i : ν.I => nw i A) (Finset.mem_univ i)
theorem nm_le {A : Jet α} {b : ℝ} (h : ∀ i : ν.I, nw i A ≤ b) : nm A ≤ b :=
  Finset.sup'_le _ _ fun i _ => h i
theorem nm_at (A : Jet α) : ∃ i : ν.I, nm A = nw i A := by
  obtain ⟨i,-,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ν.I)) fun i => nw i A
  exact ⟨i,h⟩

theorem nw_nn (i : ν.I) (A : Jet α) : 0 ≤ nw i A :=
  Finset.sum_nonneg fun u _ => mul_nonneg (ν.nn i u) (norm_nonneg _)
theorem nm_nn (A : Jet α) : 0 ≤ nm A := (nw_nn (Classical.arbitrary ν.I) A).trans (nw_le _ A)

theorem nw_term (i : ν.I) (A : Jet α) (u) : ν.w i u * ‖A u‖ ≤ nw i A :=
  Finset.single_le_sum (f := fun u => ν.w i u * ‖A u‖) (fun u _ => mul_nonneg (ν.nn i u) (norm_nonneg _)) (Finset.mem_univ u)

/-- the unperturbed coefficient costs nothing -/
theorem vac_nm (A : Jet α) : ‖A vacant‖ ≤ nm A := by
  have h := (nw_term (Classical.arbitrary ν.I) A vacant).trans (nw_le _ A)
  rwa [ν.vac, one_mul] at h

/-- every coefficient is controlled, with a constant that may depend on the alphabet: for summability only -/
theorem cf_nm (u : Slot α) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Jet α, ‖A u‖ ≤ K * nm A := by
  obtain ⟨i,hi⟩ := ν.pos u
  refine ⟨(ν.w i u)⁻¹,(inv_pos.2 hi).le,fun A => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hi, mul_comm]
  exact (nw_term i A u).trans (nw_le _ A)

theorem nw_base (i : ν.I) (z : ℂ) : nw i (base z : Jet α) = ‖z‖ := by
  unfold nw
  rw [Finset.sum_eq_single vacant]
  · simp [ν.vac]
  · intro u _ h; simp [h]
  · simp
@[simp] theorem nm_base (z : ℂ) : nm (base z : Jet α) = ‖z‖ := by
  obtain ⟨i,h⟩ := nm_at (base z : Jet α)
  rw [h, nw_base]
@[simp] theorem nm_zero : nm (0 : Jet α) = 0 := by
  obtain ⟨i,h⟩ := nm_at (0 : Jet α)
  rw [h]; simp [nw]
@[simp] theorem nm_one : nm (1 : Jet α) = 1 := (nm_base 1).trans norm_one

theorem nw_add (i : ν.I) (A B : Jet α) : nw i (A+B) ≤ nw i A + nw i B := by
  simp only [nw, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (ν.nn i u)
theorem nm_add (A B : Jet α) : nm (A+B) ≤ nm A + nm B :=
  nm_le fun i => (nw_add i A B).trans (add_le_add (nw_le i A) (nw_le i B))
theorem nm_neg (A : Jet α) : nm (-A) = nm A := by simp [nm, nw]
theorem nm_sub (A B : Jet α) : nm (A-B) ≤ nm A + nm B := by
  rw [sub_eq_add_neg]; exact (nm_add _ _).trans_eq (by rw [nm_neg])
theorem nm_sum {ι : Type*} (s : Finset ι) (A : ι → Jet α) : nm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, nm (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (nm_add _ _).trans (add_le_add_left ih _)

theorem nw_scale (i : ν.I) (z : ℂ) (A : Jet α) : nw i (base z * A : Jet α) = ‖z‖ * nw i A := by
  simp only [nw, base_mul, norm_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring
theorem nm_scale (z : ℂ) (A : Jet α) : nm (base z * A : Jet α) = ‖z‖ * nm A := by
  refine le_antisymm (nm_le fun i => ?_) ?_
  · rw [nw_scale]; exact mul_le_mul_of_nonneg_left (nw_le i A) (norm_nonneg _)
  · obtain ⟨i,h⟩ := nm_at A
    rw [h, ← nw_scale]; exact nw_le i _
theorem nm_scalar (z : ℂ) (A : Jet α) : nm (scalar z * A : Jet α) = ‖z‖ * nm A := nm_scale z A

theorem nm_mul (A B : Jet α) : nm (A*B) ≤ nm A * nm B :=
  nm_le (ν.mul A B _ _ (fun i => nw_le i A) fun i => nw_le i B)
theorem nm_pow (A : Jet α) (n : ℕ) : nm (A^n) ≤ nm A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact (nm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (nm_nn A))
theorem nm_prod {ι : Type*} (s : Finset ι) (A : ι → Jet α) : nm (∏ i ∈ s, A i) ≤ ∏ i ∈ s, nm (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (nm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (nm_nn _))

theorem nw_split (i : ν.I) (A : Jet α) : nw i A = ‖A vacant‖ + nw i (part A) := by
  rw [← nw_base (α := α) i, nw, nw, nw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u = vacant
  · simp [h]
  · simp [h]
theorem nm_split (A : Jet α) : nm A = ‖A vacant‖ + nm (part A) := by
  refine le_antisymm (nm_le fun i => ?_) ?_
  · rw [nw_split]; exact add_le_add_left (nw_le i _) _
  · obtain ⟨i,h⟩ := nm_at (part A)
    rw [h, ← nw_split]; exact nw_le i A
theorem nm_part (A : Jet α) : nm (part A) ≤ nm A := by
  rw [nm_split A]; exact le_add_of_nonneg_left (norm_nonneg _)

/-! ### reciprocal -/
theorem ngeom_bound {X : Jet α} {b : ℝ} (hb : 1 ≤ b) (hx : nm X ≤ b) : nm (geom X) ≤ 5*b^4 := by
  have pow (k : ℕ) (hk : k ≤ 4) : nm (X^k) ≤ b^4 :=
    ((nm_pow _ _).trans (pow_le_pow_left₀ (nm_nn X) hx _)).trans (pow_le_pow_right₀ hb hk)
  have h1 := pow 1 (by decide)
  have h0 := pow 0 (by decide)
  rw [pow_one] at h1
  rw [pow_zero] at h0
  unfold geom
  refine (nm_add _ _).trans ?_
  linarith only [h0,h1,pow 2 (by decide), pow 3 (by decide),pow 4 le_rfl,
    nm_sub (1 - X + X^2) (X^3),nm_add (1-X) (X^2),nm_sub 1 X]
theorem nrecip_bound {D : Jet α} {b : ℝ} (hb : 1 ≤ b) (hD : D vacant ≠ 0) (h : nm D ≤ b * ‖D vacant‖) :
    nm (recip D) ≤ 5*b^4 / ‖D vacant‖ := by
  have d : 0 < ‖D vacant‖ := norm_pos_iff.mpr hD
  have r : nm (rel D) ≤ b := by
    rw [rel, nm_scalar, norm_inv, inv_mul_le_iff₀ d, mul_comm]
    exact (nm_part D).trans h
  rw [recip, nm_scalar, norm_inv, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ngeom_bound hb r) (by positivity)
theorem nquotient_bound {D N : Jet α} {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hD : D vacant ≠ 0) (h : nm D ≤ b * ‖D vacant‖) (hN : nm N ≤ a * b * ‖D vacant‖) :
    nm (N * recip D) ≤ 5*a*b^5 := by
  have d : 0 < ‖D vacant‖ := norm_pos_iff.mpr hD
  refine (nm_mul _ _).trans ?_
  calc
    _ ≤ (a * b * ‖D vacant‖) * (5*b^4 / ‖D vacant‖) :=
      mul_le_mul hN (nrecip_bound hb hD h) (nm_nn _) (mul_nonneg (mul_nonneg ha (by linarith)) d.le)
    _ = _ := by field_simp

/-! ### exponential -/
theorem ndilate_upper {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {A : Jet α} (hz : A vacant = 0) : nm (dilate t A) ≤ t * nm A := by
  refine nm_le fun i => le_trans ?_ (mul_le_mul_of_nonneg_left (nw_le i A) ht)
  rw [nw,nw,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [dilate_cf,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
  by_cases h : u = vacant
  · simp [h,hz]
  · have hp : 1 ≤ (supp u).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mt supp_eq_empty.mp h))
    calc ν.w i u * (t^(supp u).card * ‖A u‖) ≤ ν.w i u * (t * ‖A u‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ht ht' hp).trans_eq (pow_one _)) (norm_nonneg _)) (ν.nn i u)
      _ = _ := by ring
theorem ndilate_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (A : Jet α) : t^4 * nm A ≤ nm (dilate t A) := by
  obtain ⟨i,h⟩ := nm_at A
  rw [h]
  refine le_trans ?_ (nw_le i _)
  rw [nw,nw,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [dilate_cf,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
  have hd : (supp u).card ≤ 4 := by simpa using Finset.card_le_univ (supp u)
  calc t^4 * (ν.w i u * ‖A u‖) = ν.w i u * (t^4 * ‖A u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' hd) (norm_nonneg _)) (ν.nn i u)

theorem nm_nat (n : ℕ) : nm (n : Jet α) = n := by
  rw [← map_natCast (scalar (α:=α)) n]
  change nm (base (n:ℂ) : Jet α) = n
  rw [nm_base]; simp
theorem nm_small_pow {X : Jet α} (h : nm X ≤ 1) {k : ℕ} (hk : 1 ≤ k) : nm (X^k) ≤ nm X :=
  (nm_pow _ _).trans ((pow_le_pow_of_le_one (nm_nn _) h hk).trans_eq (pow_one _))
theorem ntaylor_lip {X : Jet α} (h : nm X ≤ 1) : nm (taylor X - 1) ≤ 2 * nm X := by
  let Y := 24*X + 12*X^2 + 4*X^3 + X^4
  have eq : taylor X - 1 = scalar ((24:ℂ)⁻¹) * Y := by
    rw [taylor,← inv_24]; unfold numerator Y; ring
  have two := (nm_mul 12 (X^2)).trans (mul_le_mul_of_nonneg_left (nm_small_pow h (by decide)) (nm_nn _))
  have three := (nm_mul 4 (X^3)).trans (mul_le_mul_of_nonneg_left (nm_small_pow h (by decide)) (nm_nn _))
  have one := nm_mul 24 X
  have e12 : nm (12 : Jet α) = 12 := by simpa using nm_nat (α:=α) 12
  have e4 : nm (4 : Jet α) = 4 := by simpa using nm_nat (α:=α) 4
  have e24 : nm (24 : Jet α) = 24 := by simpa using nm_nat (α:=α) 24
  rw [e12] at two
  rw [e4] at three
  rw [e24] at one
  have hy : nm Y ≤ 41 * nm X := by
    unfold Y
    refine (nm_add _ _).trans ?_
    linarith only [one,two,three,nm_small_pow h (k:=4) (by decide),
      nm_add (24*X + 12*X^2) (4*X^3), nm_add (24*X) (12*X^2)]
  rw [eq,nm_scalar,norm_inv]
  norm_num
  linarith [nm_nn X]
theorem ntaylor_small {X : Jet α} (h : nm X ≤ 1) : nm (taylor X) ≤ 3 := by
  have hx := nm_add (taylor X - 1) 1
  rw [sub_add_cancel,nm_one] at hx
  linarith only [hx,h,ntaylor_lip h]
theorem nexp_small {X : Jet α} (h : nm (part X) ≤ 1) : nm (expJ X) ≤ Real.exp (X vacant).re * 3 := by
  rw [expJ,nm_scalar,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (ntaylor_small h) (Real.exp_pos _).le
theorem nexp_lip {X : Jet α} (h : nm X ≤ 1) : nm (expJ X - 1) ≤ 6 * nm X := by
  have hz := vac_nm X
  have hy := (nm_part X).trans h
  have de := Complex.norm_exp_sub_one_le (hz.trans h)
  have eq : expJ X - 1 = scalar (Complex.exp (X vacant)-1) * taylor (part X) + (taylor (part X)-1) := by
    rw [expJ,map_sub,map_one,sub_mul,one_mul]; abel
  rw [eq]
  refine (nm_add _ _).trans ?_
  rw [nm_scalar]
  have ht := mul_le_mul de (ntaylor_small hy) (nm_nn _) (by positivity)
  linarith only [ht,ntaylor_lip hy,nm_split X,nm_nn (part X)]
theorem nresidual {X : Jet α} {r : ℝ} (h : nm X ≤ r) (hr : r ≤ 1) : nm (1 - expJ (-X)) ≤ 6 * r := by
  rw [← nm_neg,neg_sub]
  have h' : nm (-X) ≤ r := (nm_neg X).trans_le h
  exact (nexp_lip (h'.trans hr)).trans (by gcongr)

/-! ### events and densities of a history -/
theorem nshifted_product {ι : Type*} (s : Finset ι) (X : ι → Jet α) :
    nm (∏ i ∈ s, (1+X i)) ≤ Real.exp (∑ i ∈ s, nm (X i)) := by
  rw [Real.exp_sum]
  refine (nm_prod _ _).trans (Finset.prod_le_prod (fun _ _ => nm_nn _) fun i _ => ?_)
  refine (nm_add _ _).trans ?_
  rw [nm_one,add_comm]
  exact Real.add_one_le_exp _
theorem ndilated_bare {ι : Type*} {s : Finset ι} {X : ι → Jet α} {V : Jet α} {C : ℝ} (hC : 1 ≤ C)
    (hx : ∀ i ∈ s, X i vacant = 0) (ho : ∑ i ∈ s, nm (X i) ≤ C) (hv : nm (part V) ≤ C) :
    nm (dilate C⁻¹ (bare s X V)) ≤ Real.exp 1 * (Real.exp (V vacant).re * 3) := by
  have hp := zero_lt_one.trans_le hC
  have hn := (inv_pos.mpr hp).le
  have hi : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hx' : ∑ i ∈ s, nm (dilate C⁻¹ (X i)) ≤ 1 := by
    refine (Finset.sum_le_sum (fun i h => ndilate_upper hn hi (hx i h))).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ho hn).trans_eq (inv_mul_cancel₀ hp.ne')
  have hv' : nm (part (dilate C⁻¹ V)) ≤ 1 := by
    rw [← dilate_part]
    exact (ndilate_upper hn hi (part_vacant V)).trans
      ((mul_le_mul_of_nonneg_left hv hn).trans_eq (inv_mul_cancel₀ hp.ne'))
  rw [bare,map_mul,map_prod,dilate_exp,← dilate_vacant V C⁻¹]
  simp only [map_add,map_one]
  exact (nm_mul _ _).trans (mul_le_mul
    ((nshifted_product _ _).trans (Real.exp_le_exp.mpr hx')) (nexp_small hv') (nm_nn _) (Real.exp_pos _).le)
theorem nbare_bound {ι : Type*} {s : Finset ι} {X : ι → Jet α} {V : Jet α} {C : ℝ} (hC : 1 ≤ C)
    (hx : ∀ i ∈ s, X i vacant = 0) (ho : ∑ i ∈ s, nm (X i) ≤ C) (hv : nm (part V) ≤ C) :
    nm (bare s X V) ≤ Real.exp (V vacant).re * (3 * Real.exp 1 * C^4) := by
  have hp := zero_lt_one.trans_le hC
  have b := (ndilate_lower (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ hC) _).trans (ndilated_bare hC hx ho hv)
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos hp _)] at b
  exact b.trans_eq (by ring)

/-! ### integral, series, measurability -/
section integral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet α}

theorem nm_meas (h : ∀ u, Measurable fun x => f x u) : Measurable fun x => nm (f x) := by
  unfold nm nw
  have e : (fun x => Finset.univ.sup' Finset.univ_nonempty fun i : ν.I => ∑ u, ν.w i u * ‖f x u‖) =
      Finset.univ.sup' Finset.univ_nonempty fun (i : ν.I) x => ∑ u, ν.w i u * ‖f x u‖ := by
    funext x; rw [Finset.sup'_apply]
  rw [e]
  exact Finset.measurable_sup' _ fun i _ => Finset.measurable_sum _ fun u _ => ((h u).norm.const_mul _)

theorem nm_integrable (h : FH.C86Z.IntJ μ f) : Integrable (fun x => nm (f x)) μ := by
  unfold nm nw
  have e : (fun x => Finset.univ.sup' Finset.univ_nonempty fun i : ν.I => ∑ u, ν.w i u * ‖f x u‖) =
      Finset.univ.sup' Finset.univ_nonempty fun (i : ν.I) x => ∑ u, ν.w i u * ‖f x u‖ := by
    funext x; rw [Finset.sup'_apply]
  rw [e]
  refine Finset.sup'_induction _ _ (p := fun g => Integrable g μ) (fun a ha b hb => ha.sup hb) fun i _ => ?_
  exact integrable_finset_sum _ fun u _ => (h u).norm.const_mul _

theorem nm_intJ (h : FH.C86Z.IntJ μ f) : nm (FH.C86Z.intJ μ f) ≤ ∫ x, nm (f x) ∂μ := by
  refine nm_le fun i => ?_
  have hi : Integrable (fun x => nw i (f x)) μ := integrable_finset_sum _ fun u _ => (h u).norm.const_mul _
  refine le_trans ?_ (integral_mono hi (nm_integrable h) fun x => nw_le i (f x))
  unfold nw FH.C86Z.intJ
  rw [integral_finset_sum _ fun u _ => (h u).norm.const_mul _]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (ν.nn i u)

/-- a bound of the norm gives integrability of every coefficient -/
theorem int_of_nm (h : ∀ u, AEStronglyMeasurable (fun x => f x u) μ) {g : Ω → ℝ} (hg : Integrable g μ)
    (b : ∀ᵐ x ∂μ, nm (f x) ≤ g x) : FH.C86Z.IntJ μ f := by
  intro u
  obtain ⟨K,h0,hK⟩ := cf_nm (α := α) u
  exact (hg.const_mul K).mono' (h u) (b.mono fun x hx => (hK _).trans (mul_le_mul_of_nonneg_left hx h0))
end integral

theorem nm_sumJ {ι : Type*} (g : ι → Jet α) {B : ℝ} (h : ∀ T : Finset ι, ∑ i ∈ T, nm (g i) ≤ B) :
    nm (FH.C86Z.sumJ g) ≤ B ∧ FH.C86Z.Summ g := by
  have s := summable_of_sum_le (f := fun i => nm (g i)) (fun i => nm_nn _) h
  have su (u : Slot α) : Summable fun i => ‖g i u‖ := by
    obtain ⟨K,h0,hK⟩ := cf_nm (α := α) u
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hK (g i)) (s.mul_left K)
  refine ⟨nm_le fun i => ?_, fun u => (su u).of_norm⟩
  calc nw i (FH.C86Z.sumJ g) ≤ ∑ u, ∑' k, ν.w i u * ‖g k u‖ := Finset.sum_le_sum fun u _ => by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (su u)) (ν.nn i u)
    _ = ∑' k, nw i (g k) := (Summable.tsum_finsetSum fun u _ => (su u).mul_left _).symm
    _ ≤ ∑' k, nm (g k) := Summable.tsum_le_tsum (fun k => nw_le i _)
        (Summable.of_nonneg_of_le (fun k => nw_nn i _) (fun k => nw_le i _) s) s
    _ ≤ B := s.tsum_le_of_sum_le h
end Jet

/-- the old norm -/
def Wt.one (α : Type) [Fintype α] : Wt α where
  I := Unit
  fin := inferInstance
  ne := inferInstance
  w _ _ := 1
  nn _ _ := zero_le_one
  vac _ := rfl
  pos _ := ⟨(),zero_lt_one⟩
  mul A B a b ha hb _ := by
    have ha := ha ()
    have hb := hb ()
    simp only [one_mul] at ha hb ⊢
    exact (Jet.mass_mul A B).trans (mul_le_mul ha hb (Jet.mass_nn _) ((Jet.mass_nn _).trans ha))

#print axioms Jet.nbare_bound
#print axioms Jet.nm_intJ
#print axioms Jet.nm_sumJ
end FH.W13
