/-
Marked kernel comparison. No measurability of the ordinary graph tests or
ordinary interaction is assumed. In particular no loss arises from sorting.
-/
import FH.Cut_Paid
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)
variable {U : List Timed} {f : FHG.FreeList → ℝ≥0∞} {φ : History → ℝ} {H : Hs d → ℝ≥0∞}
open FH.HX.Sh

omit [NeZero J] in
theorem fresh_meas (e : ExB d J) (n : ℕ) :
    MeasurableSet {ts : Fin n → ℝ | Fresh e ts} := by
  have he : {ts : Fin n → ℝ | Fresh e ts} =
      {ts | ∀ i, ∀ j, ts i ≠ e.2.2.1.2 j} := by
    ext ts
    constructor
    · exact fun h i j => h i _ (mem_acs'.mpr ⟨j,rfl⟩)
    · intro h i a ha
      obtain ⟨j,rfl⟩ := mem_acs'.mp ha
      exact h i j
  rw [he]
  exact mall fun i => mall fun _ => (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl

def lower (P : Params) (g : ℝ) (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (H : Hs d → ℝ≥0∞) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) : ℝ≥0∞ :=
  if ts ∈ Ti V.1 J n ∧ Fresh e ts then ∑' w, weightTor P g V G e H ev w ts else 0

theorem lower_meas (P : Params) (g : ℝ) (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (hH : Measurable H) (n : ℕ) (ev : Fin n → Ev0 V.1) :
    Measurable fun ts => lower P g V G e H n ts ev :=
  Measurable.ite ((Ti_meas V.1 n).inter (fresh_meas e n))
    (Measurable.ennreal_tsum fun w => weight_meas P g V G e hH ev w) measurable_const

theorem lower_eq (P : Params) (g : ℝ) (V : CbB d J) (G : Finset (MkB d J))
    (e : ExB d J) (h : Rok V.1 e) (hH : Measurable H) :
    (∫⁻ ω : HB d J, H ω.1 ∂kerC P g V.1 G e) =
      ∑' n : ℕ, ∑' ev : Fin n → Ev0 V.1,
        ∫⁻ ts in Ti V.1 J n, lower P g V G e H n ts ev := by
  rw [tor_integral P g V G e h hH]
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (Ti_meas V.1 n),ae_restrict_of_ae (fresh_ae e n)] with ts ht hf
  exact (if_pos ⟨ht,hf⟩).symm

theorem upper_le (P : Params) (g : ℝ) (Q : Box) (lam : Record)
    (U : List Timed) (m : ℕ) (φ : History → ℝ) (f : FHG.FreeList → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ev : Fin n → Ev0 Q,
      ∫⁻ ts in simplex Q n, upper P g Q lam U m φ f n ts ev) ≤
    er (g ^ m) * FHG.kernelF P g 0 φ Q lam.wlo lam.whi (lam.timed ++ U) f := by
  unfold FHG.kernelF
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  let F := fun ev : Fin n → FreeEvent =>
    ∫⁻ ts in simplex Q n, er (g ^ m) *
      (weight P g 0 φ Q lam.wlo lam.whi (lam.timed ++ U) ts ev * f ⟨n,ts,ev⟩)
  let S : Set (Fin n → FreeEvent) := {ev | ∀ i, (ev i).ok Q.sites}
  have h : (∑' ev : Fin n → Ev0 Q, ∫⁻ ts in simplex Q n, upper P g Q lam U m φ f n ts ev) =
      ∑' ev : S, F ev.1 := (okEquiv Q n).tsum_eq (fun ev => F ev.1)
  rw [h,tsum_subtype S F,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases he : ev ∈ S
  · rw [Set.indicator_of_mem he]
  · rw [Set.indicator_of_notMem he]
    exact zero_le _

theorem kernel_le (h : adC P g V.1 e) (hg : 0 ≤ g) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (hH : Measurable H) (hc : Compared V G e U H φ f) :
    (∫⁻ ω : HB d J, H ω.1 ∂kerC P g V.1 G e) ≤
    er (g ^ srcs G) * FHG.kernelF P g 0 φ V.1 (rcB V.1 e).wlo (rcB V.1 e).whi
      ((rcB V.1 e).timed ++ U) f := by
  rw [lower_eq P g V G e h.1 hH]
  refine le_trans (ENNReal.tsum_le_tsum fun n => rotate_le (cb_len V) _ _
    (lower_meas P g V G e hH) ?_ n) (upper_le _ _ _ _ _ _ _ _)
  intro n ts ev
  unfold lower
  split_ifs with h'
  · exact seam_bound h hg hG hU hc h'.1 h'.2 ev
  · exact zero_le _

theorem mass_le (h : adC P g V.1 e) (hg : 0 ≤ g) (hG : Interior V.1 G) (hU : Units V.1 G U) :
    kerC P g V.1 G e Set.univ ≤
    er (g ^ srcs G) * FHG.kernelF P g 0 0 V.1 (rcB V.1 e).wlo (rcB V.1 e).whi
      ((rcB V.1 e).timed ++ U) (fun _ => 1) := by
  rw [← lintegral_one]
  refine kernel_le (H:=fun _ => 1) h hg hG hU measurable_const ?_
  intro n ts ev w σ ht hf hs ha hk
  simp [er]

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.kernel_le
#print axioms FH.RiskH.Marked.mass_le

