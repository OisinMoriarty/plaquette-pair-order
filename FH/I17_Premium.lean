/- Remove flag trials at their actual premiums before estimating inactive event counts. -/
import FH.I17_Prefix
import FH.F7_Charges
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {r₀ : ℝ}

theorem premium_le (hf : ∀ F ∈ Fl, 0 ≤ F.r ∧ F.rho ≤ 2) :
    premium Fl ≤ 2 * F7.load Fl := by
  unfold premium F7.load
  induction Fl with
  | nil => simp
  | cons a l ih =>
    have ha := hf a (by simp)
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha.2 (Real.rpow_nonneg ha.1 _))
      (ih fun f h => hf f (by simp [h]))

theorem premium_units (hf : FlagsOk P r₀ s Q Fl) (hd : 0 ≤ P.δ)
    (h₀ : 0 ≤ r₀) (hs : 1 ≤ s) (G : Graph) :
    premium Fl ≤ 2 * F7.units Q G Fl := by
  have hb := Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr hd)
  refine (premium_le fun F hF => ⟨h₀.trans (hf.scale F hF).1,
    by linarith [(hf.coef F hF).2]⟩).trans ?_
  unfold F7.units
  linarith [Nat.cast_nonneg (α:=ℝ) (nFull Q G)]

theorem prob_one (rk : RankRule) (P : Params) (H : ℝ≥0∞) (h : MHist) (Fl : List Flag) :
    (Fl.map fun F => F.prob rk P H h).prod ≤ 1 := by
  induction Fl with
  | nil => exact le_rfl
  | cons F L ih =>
    rw [List.map_cons,List.prod_cons]
    exact (mul_le_of_le_one_left' (FH.U.prob_le_oneF rk P H F h)).trans ih

theorem omit_flags (rk : RankRule) (P : Params) (g : ℝ) (b : Fin 3 → ℝ)
    (Φ : MPot) (E : ExtM) (Q : Box) (lam : Record) (G : Graph)
    (H : ℝ≥0∞) (Fl : List Flag) (f : FreeList → ℝ≥0∞) :
    Zw rk P g b Φ E Q lam G H Fl f ≤
      BP.E (premium Fl) * Zw rk P g b Φ E Q lam G H [] f := by
  unfold Zw
  rw [← mul_assoc]
  refine mul_le_mul' ?_ ?_
  · unfold BP.E premium
    simp only [List.map_nil,List.sum_nil,add_zero,er_exp]
    rw [add_comm]
  unfold ZG kernelF
  refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    lintegral_mono fun ts => ?_) _
  simp only [List.map_nil,List.prod_nil,one_mul]
  exact mul_le_mul_left' (mul_le_of_le_one_left' (prob_one rk P H _ Fl)) _

#print axioms omit_flags
end FH.I17
