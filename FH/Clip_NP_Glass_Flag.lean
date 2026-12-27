/-
The finite product of the actual averaged failure indicators is a bounded
observable of the interior, including for fixed marker lists and prior to
averaging over the parent. Only the supporting trial-law geometry is used.
-/
import FH.Clip_NP_Glass_Change
import FH.Trials_Reduce
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {c : Cst} {C₅ R₀ : ℝ} {n : ℕ} {x : Fin n → M.Pt} {r : Fin n → ℝ}
  (hM : Mod6 M mG Ki ok g A c C₅ R₀)

theorem trprob (M : PM) (x : M.Pt) (r : ℝ) (k : ℕ)
    (h : ∀ v, IsProbabilityMeasure (M.law v x r)) : IsProbabilityMeasure (M.trLaw x r k) := by
  haveI := h
  have me : ∀ v : M.Conv, Measurable fun Q : Fin k → M.Cb => (v, Q) :=
    fun _ => measurable_const.prodMk measurable_id
  constructor
  unfold PM.trLaw
  rw [Measure.smul_apply, Measure.finset_sum_apply]
  simp only [Measure.map_apply (me _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

def miss (M : PM) (g : ℝ) (G : ML M) (x : Fin n → M.Pt) (r : Fin n → ℝ) (ω : M.Hist) :=
  ∏ i, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))

include hM in
theorem miss_m (G : ML M) (p : ∀ i v, IsProbabilityMeasure (M.law v (x i) (r i))) :
    Measurable (miss M g G x r) :=
  Finset.measurable_prod _ fun i _ => fail_int hM _ _ _ (trprob _ _ _ _ (p i)) G

theorem miss_le (g : ℝ) (G : ML M) (p : ∀ i v, IsProbabilityMeasure (M.law v (x i) (r i)))
    (ω : M.Hist) : miss M g G x r ω ≤ 1 := by
  unfold miss
  refine Finset.prod_le_one' ?_
  intro i _
  haveI := trprob M (x i) (r i) (M.nT g (r i)) (p i)
  refine le_trans (lintegral_mono (g:=fun _ => (1:ℝ≥0∞)) fun t => ?_) (by simp)
  rcases fail01 (g:=g) t ω G with h|h <;> simp [h,er]

include hM in
theorem miss_loc (G : ML M) (u v : M.Hist)
    (p : ∀ i, ∀ᵐ t ∂M.trLaw (x i) (r i) (M.nT g (r i)),
      ∀ l, A (M.cells (t.2 l)) u v) :
    miss M g G x r u = miss M g G x r v := by
  unfold miss
  refine Finset.prod_congr rfl fun i _ => lintegral_congr_ae ((p i).mono fun t h => ?_)
  have e (l) := hM.loc (t.2 l) _ (u,G) (v,G) (Finset.Subset.refl _)
    (show Same M A (M.cells (t.2 l)) (u,G) (v,G) from ⟨h l,rfl⟩)
  dsimp only at e
  simp only [PM.fail,e]

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.miss_loc
