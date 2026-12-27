/-
Final trial-law dominated convergence step. The exceptional set may
depend on the tested trajectories, including both fixed and moving ones.
-/
import FH.Clip_NP_Lens_Ratio
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

variable {M : PM} {g : ℝ}
  {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {U : Pot M} {F : Fam M g} {L : Label M g} {j : ℕ} {x : M.Pt}
  {G : ML M} {Q : M.Cb} {n : ℕ} {q : Tr M n}
  (f : Basis A j U F)
local notation "Rj" => f.c.Rj f.R₀ j

theorem Basis.output {a : M.Hist} {b : ℕ → M.Hist} (e : f.Fit L)
    (r : ∀ᵐ q ∂M.trLaw L.anchor Rj (M.nT g Rj),
      ∀ i, ∃ Slip, Relay f L q i G a b Slip) :
    Tendsto (fun m => GA U L Rj 0 (b m) G) atTop (𝓝 (GA U L Rj 0 a G)) := by
  unfold FH.C.GA excl
  by_cases h : M.has (M.B L.anchor (4 * Rj)) G
  · simp only [if_pos h]
    exact tendsto_const_nhds
  simp only [if_neg h]
  haveI := (f.trials L.anchor (M.nT g Rj)).1
  refine tendsto_integral_of_dominated_convergence (fun _ =>
    ∑ _i : Fin (M.nT g Rj), 3 * L.book f.c.c₀) (fun m =>
    ((CN.GAsum_meas f.md f.hc f.th f.st e 0 _ G).comp
      ((measurable_const (a := b m)).prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun m => (f.trials _ _).2.mono fun q hq => ?_)
    (r.mono fun q hq => ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact CN.GAi_le f.md f.hc f.th f.hk f.st e hq i h (f.dy _)
  · refine tendsto_finset_sum _ fun i _ => ?_
    obtain ⟨_,hi⟩ := hq i
    exact hi.ratio e h
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Basis.output
