/-
The pushforward placement law of a trial, including its exact normalization.
-/
import FH.Trials_Average
import FH.R6_Geo
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3 Flag cand cubeS placeE)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)

theorem cube_meas (u : ℝ) : MeasurableSet (cubeS (1 / 8) u) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem cube_volume (u : ℝ) : volume (cubeS (1 / 8) u) = er (u / 4) ^ 3 := by
  unfold cubeS
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,show 1 / 8 * u - -(1 / 8 * u) = u / 4 by ring,er]
  ring

def placement (r : ℝ) : Set (ℝ × V3) :=
  {p | r ≤ p.1 ∧ p.1 ≤ 2 * r ∧ p.2 ∈ cubeS (1 / 8) p.1}

def pdf (r : ℝ) (p : ℝ × V3) : ℝ≥0∞ := er (r⁻¹ * (p.1 / 4)⁻¹ ^ 3)

theorem pdf_meas (r : ℝ) : Measurable (pdf r) :=
  ((((measurable_fst.div_const _).inv.pow_const 3)).const_mul _).ennreal_ofReal

theorem pdf_value (hr : 0 < r) {u : ℝ} (hu : 0 < u) (v : V3) :
    pdf r (u,v) = (er r)⁻¹ * (volume (cubeS (1 / 8) u))⁻¹ := by
  dsimp only [pdf]
  rw [cube_volume,er,er,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hr,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.inv_pow]

theorem slice (hr : 0 < r) {F : ℝ × V3 → ℝ≥0∞} (hF : Measurable F) (u : ℝ) :
    (∫⁻ v : V3, (placement r).indicator (fun z => pdf r z * F z) (u,v)) =
      (Set.Icc r (2*r)).indicator (fun u => (er r)⁻¹ *
        placeE (1/8) u (fun v => F (u,v))) u := by
  by_cases hu : u ∈ Set.Icc r (2*r)
  · have h0 := hr.trans_le hu.1
    rw [Set.indicator_of_mem hu]
    have he : (fun v => (placement r).indicator (fun z => pdf r z * F z) (u,v)) =
        (cubeS (1 / 8) u).indicator (fun v => ((er r)⁻¹ * (volume (cubeS (1 / 8) u))⁻¹) * F (u,v)) := by
      funext v
      by_cases hv : v ∈ cubeS (1 / 8) u
      · rw [Set.indicator_of_mem hv,Set.indicator_of_mem (show (u,v) ∈ placement r from ⟨hu.1,hu.2,hv⟩)]
        exact congrArg (· * F (u,v)) (pdf_value hr h0 v)
      · rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem (fun h => hv h.2.2)]
    have mm : Measurable fun v => F (u,v) := hF.comp (measurable_const.prodMk measurable_id)
    rw [he,lintegral_indicator (cube_meas u),lintegral_const_mul _ mm,placeE,mul_assoc]
  · rw [Set.indicator_of_notMem hu,lintegral_congr (g:=fun _ => 0) fun v =>
      Set.indicator_of_notMem (fun h => hu ⟨h.1,h.2.1⟩) _,lintegral_zero]

theorem place_int (v : Cv8) (a : V3) (hr : 0 < r) {F : Box → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Q, F Q ∂lawT v a r) =
      (er r)⁻¹ * ∫⁻ u in Set.Icc r (2*r), placeE (1/8) u
        (fun b => F (cand (phs v) a u b)) := by
  let A := fun p : ℝ × V3 => cand (phs v) a p.1 p.2
  have ha : Measurable A := cand_meas _ _
  have hm : Measurable (fun p => F (A p)) := hF.comp ha
  have hp : MeasurableSet (placement r) := supp_meas r
  change (∫⁻ Q, F Q ∂((volume.restrict (placement r)).withDensity (pdf r)).map A) = _
  rw [lintegral_map hF ha,lintegral_withDensity_eq_lintegral_mul _ (pdf_meas r) hm,
    ← lintegral_indicator hp,
    Measure.volume_eq_prod,
    show pdf r * (fun p => F (A p)) = fun p => pdf r p * F (A p) from rfl,
    lintegral_prod _ (((pdf_meas r).mul hm).indicator hp).aemeasurable,
    lintegral_congr (slice hr hm),lintegral_indicator measurableSet_Icc,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hr))]

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.place_int

