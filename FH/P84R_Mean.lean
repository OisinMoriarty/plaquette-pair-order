/-
Averaging in an arbitrary placement parameter commutes with the marked
torus integral. This includes the skew factor and nonempty prescriptions.
-/
import FH.P84R_Record
import FH.P84R_Weight
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
open FHG (ZT tbox weightT perW)
variable {P : Params} {Φ : FHG.MPot} {g : ℝ} {y : FHG.Fld} {d J : ℕ} {G : FHG.Graph}
    {f b : FHG.THist → ℝ≥0∞}

def TM (d J : ℕ) (G : FHG.Graph) (f : FHG.THist → ℝ≥0∞) : Prop :=
  ∀ (w : Word) (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun t =>
    f (hist d J w G ev t)

theorem TM.mul (h : TM d J G f) (k : TM d J G b) : TM d J G (fun x => f x*b x) :=
  fun w n ev => (h w n ev).mul (k w n ev)

theorem ZT_mono (a : ∀ h, f h ≤ b h) :
    ZT P g y Φ d J G f ≤ ZT P g y Φ d J G b := by
  unfold ZT
  exact mul_le_mul_left' (Finset.sum_le_sum fun _ _ => ENNReal.tsum_le_tsum fun _ =>
    ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => mul_le_mul_left' (a _) _) _

theorem ZT_add (hΦ : PMeas Φ) (h : TM d J G f) (b : FHG.THist → ℝ≥0∞) :
    ZT P g y Φ d J G (fun x => f x+b x) = ZT P g y Φ d J G f + ZT P g y Φ d J G b := by
  unfold ZT
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun ev => ?_
  erw [← lintegral_add_left ((weight_meas hΦ P g y d J (perW w) G ev).mul (h (perW w) n ev))]
  exact lintegral_congr fun _ => mul_add _ _ _

theorem ZT_scale (a : ℝ≥0∞) (ha : a ≠ ⊤) (f : FHG.THist → ℝ≥0∞) :
    ZT P g y Φ d J G (fun x => a*f x) = a * ZT P g y Φ d J G f := by
  unfold ZT
  rw [mul_left_comm a _ _]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun _ => ?_
  rw [← lintegral_const_mul' _ _ ha]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

variable {Y : Type} [MeasurableSpace Y] {X : Y → FHG.THist → ℝ≥0∞}
def TJ (d J : ℕ) (G : FHG.Graph) (X : Y → FHG.THist → ℝ≥0∞) : Prop :=
  ∀ (w : Word) (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun z : (Fin n → ℝ) × Y =>
    X z.2 (hist d J w G ev z.1)

theorem TJ.left (h : TJ d J G X) (a : TM d J G f) :
    TJ d J G (fun u x => f x * X u x) :=
  fun w n ev => ((a w n ev).comp measurable_fst).mul (h w n ev)

theorem TJ.fold (h : TJ d J G X) (μ : Measure Y) [SFinite μ] :
    TM d J G (fun x => ∫⁻ v, X v x ∂μ) :=
  fun w n ev => (h w n ev).lintegral_prod_right'

theorem weight_fin (P g y Φ x) : weightT P g y Φ x ≠ ⊤ := by
  unfold weightT
  split
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  exact ENNReal.zero_ne_top

set_option maxHeartbeats 600000 in
theorem ZT_integral (hΦ : PMeas Φ) (h : TJ d J G X) (μ : Measure Y) [SFinite μ] :
    ZT P g y Φ d J G (fun x => ∫⁻ v, X v x ∂μ) =
      ∫⁻ v, ZT P g y Φ d J G (X v) ∂μ := by
  have hX : ∀ (w : Fin d × Fin d → Letter) (n : ℕ) (ev : Fin n → FreeEvent),
      Measurable fun z : (Fin n → ℝ) × Y =>
        weightT P g y Φ (hist d J (perW w) G ev z.1) *
          X z.2 (hist d J (perW w) G ev z.1) :=
    fun w n ev => ((weight_meas hΦ P g y d J _ G ev).comp measurable_fst).mul (h _ n ev)
  unfold ZT
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  erw [lintegral_finset_sum _ (fun w _ => Measurable.ennreal_tsum fun n =>
    Measurable.ennreal_tsum fun ev => (hX w n ev).lintegral_prod_left')]
  refine Finset.sum_congr rfl fun w _ => ?_
  erw [lintegral_tsum (fun n => (Measurable.ennreal_tsum fun ev =>
    (hX w n ev).lintegral_prod_left').aemeasurable)]
  refine tsum_congr fun n => ?_
  erw [lintegral_tsum (fun ev => (hX w n ev).lintegral_prod_left'.aemeasurable)]
  refine tsum_congr fun ev => ?_
  erw [← lintegral_lintegral_swap (hX w n ev).aemeasurable]
  exact lintegral_congr fun ts =>
    (lintegral_const_mul' _ _ (weight_fin P g y Φ (hist d J (perW w) G ev ts))).symm

theorem cube_vol (u : ℝ) (a : 0 < u) :
    (volume (cubeS (1/8) u))⁻¹ ≠ ⊤ := by
  have k : 0 < (1/8:ℝ)*u := by positivity
  exact ENNReal.inv_ne_top.mpr (by
    unfold cubeS
    rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
      Real.volume_Icc]
    simp only [sub_neg_eq_add]
    positivity)

theorem ZT_place {X : V3 → FHG.THist → ℝ≥0∞} (hΦ : PMeas Φ)
    (h : TJ d J G X) {u : ℝ} (a : 0 < u) :
    ZT P g y Φ d J G (fun x => placeE (1/8) u fun v => X v x) =
      placeE (1/8) u fun v => ZT P g y Φ d J G (X v) := by
  unfold placeE
  rw [ZT_scale _ (cube_vol u a),ZT_integral hΦ h]

#print axioms ZT_add
#print axioms ZT_scale
#print axioms ZT_integral
#print axioms ZT_place
end FH.P84R
