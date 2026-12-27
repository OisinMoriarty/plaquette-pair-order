/-
A fixed ordinary phase is an admissible flag law. Its success probability is
bounded by the torus one when each successful placement lifts almost everywhere.
-/
import FH.Trials_Place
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

variable {ph : Phase} {rec : Box → Record}

def unitFlag (b : V3) (r : ℝ) (ph : Phase) : FHG.Flag :=
  ⟨b,r,0,.trials,true,fun p => if p = ph then 1 else 0⟩

theorem flag_law (b : V3) (r : ℝ) (ph : Phase) :
    ∑' p, (unitFlag b r ph).law p = 1 := by
  rw [tsum_eq_single ph]
  · exact if_pos rfl
  · exact fun p hp => if_neg hp

theorem prob_eq (b : V3) (r : ℝ) (ph : Phase) (P : Params) (g : ℝ) (rec : Box → Record) :
    (unitFlag b r ph).probR P (FHG.Hof g) rec =
      (1 - (unitFlag b r ph).padmR P (FHG.Hof g) rec) ^ ⌈TT P (FHG.Hof g) r ^ 2⌉₊ := rfl

theorem avg_eq (b : V3) (r : ℝ) (ph : Phase) (f : Box → ℝ≥0∞) :
    (unitFlag b r ph).avg f =
      (er r)⁻¹ * ∫⁻ u in Set.Icc r (2*r), placeE (1/8) u (fun z => f (cand ph b u z)) := by
  unfold FHG.Flag.avg
  rw [tsum_eq_single ph]
  · simp [unitFlag]
    rfl
  · intro p hp
    simp [unitFlag,hp]

def Lifts (a b : V3) (r : ℝ) (v : Cv8) (ph : Phase) (P : Params) (g : ℝ)
    (rec : Box → Record) (B : Set (CbB d J)) : Prop :=
  ∀ᵐ u ∂volume.restrict (Set.Icc r (2*r)),
    ∀ᵐ z ∂volume.restrict (cubeS (1/8) u),
    Admitted P (FHG.Hof g) (cand ph b u z) (rec (cand ph b u z)) →
      cand (phs v) a u z ∈ (Subtype.val : CbB d J → Box) '' B

theorem success_le {B : Set (CbB d J)} (hr : 0 < r) (hB : MeasurableSet B)
    (hl : Lifts a b r v ph P g rec B) :
    (unitFlag b r ph).padmR P (FHG.Hof g) rec ≤
      ((lawT v a r).comap (Subtype.val : CbB d J → Box)) B := by
  have me : MeasurableEmbedding (Subtype.val : CbB d J → Box) := MeasurableEmbedding.subtype_coe cb_meas
  have h := me.measurableSet_image.mpr hB
  have mi : Measurable (((Subtype.val : CbB d J → Box) '' B).indicator (1 : Box → ℝ≥0∞)) :=
    measurable_const.indicator h
  rw [me.comap_apply,← lintegral_indicator_one h,place_int v a hr mi,
    FHG.Flag.padmR,avg_eq]
  refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (zero_le _)
  refine hl.mono fun u hu => mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (zero_le _)
  refine hu.mono fun z hz => ?_
  split_ifs with h'
  · rw [Set.indicator_of_mem (hz h')]
    exact le_rfl
  · exact zero_le _

theorem miss_le (hr : 3000 ≤ r) (hp : 200 * r ≤ min (d:ℝ) J)
    (hB : MeasurableSet (accepted (pmC d J P hor) g G ω))
    (hl : Lifts a b r v ph P g rec (accepted (pmC d J P hor) g G ω)) :
    miss (pmC d J P hor) g a r ((pmC d J P hor).nT g r) G v ω ≤
      (unitFlag b r ph).probR P (FHG.Hof g) rec := by
  let μ := (lawT v a r).comap (Subtype.val : CbB d J → Box)
  haveI : IsProbabilityMeasure μ := (lawC v a hr hp).1
  have hs := success_le (by linarith) hB hl
  rw [prob_eq]
  let S : Set (CbB d J) := accepted (pmC d J P hor) g G ω
  have hm : MeasurableSet S := hB
  change μ Sᶜ ^ ⌈TT P (FHG.Hof g) r ^ 2⌉₊ ≤ _
  rw [measure_compl hm (measure_ne_top _ _),measure_univ]
  exact pow_le_pow_left₀ (zero_le _) (tsub_le_tsub_left hs _) _

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.miss_le

