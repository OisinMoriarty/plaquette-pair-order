/-
A zero-field continuity criterion for the whole potential meeting a box,
using the existing summability bound and the unchanged term supports.
-/
import FH.Clip_NP_Lens_Threshold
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

theorem series {c : Cst} {r : ℝ} (hc : c.Ok) (h1 : 1 ≤ r)
    (h17 : FH.C.C17 c r j U) (hg : ∀ i, U.gen i < j) (X : Finset M.Cell) (G : ML M)
    (a : M.Hist) (b : ℕ → M.Hist) (lim : ∀ i, ¬ Disjoint (U.sup i) X →
      Tendsto (fun n => U.val i (b n) G 0) atTop (𝓝 (U.val i a G 0))) :
    Tendsto (fun n => U.on X 0 (b n) G) atTop (𝓝 (U.on X 0 a G)) := by
  letI : MeasurableSpace U.ι := ⊤
  haveI : MeasurableSingletonClass U.ι := ⟨fun _ => trivial⟩
  obtain ⟨w, w0, w1, w2, -⟩ :=
    maj hc h1 h17 hg X (fun _ => 1) fun _ => zero_le_one
  let z (h : M.Hist) (i : U.ι) := if Disjoint (U.sup i) X then 0 else U.val i h G 0
  have bd (h i) : ‖z h i‖ ≤ w i := by
    unfold z
    split_ifs with e
    · rw [norm_zero]
      exact w0 i
    · obtain ⟨h3,h4⟩ := w1 i e
      rw [h4,one_mul]
      exact toR h3 ((norm_zero : ‖(0 : Fld)‖ = 0).trans_le (del0 hc h1 _).le) _ _
  have it (h) : Integrable (z h) Measure.count :=
    integrable_count_iff.mpr (w2.of_nonneg_of_le (fun i => norm_nonneg _) (bd h))
  have eq (h) : U.on X 0 h G = ∫ i, z h i ∂Measure.count := by
    rw [integral_countable' (it h)]
    simp [Pot.on,measureReal_def,z]
  simp_rw [eq]
  refine tendsto_integral_of_dominated_convergence w
    (fun n => (it _).aestronglyMeasurable) ?_ (fun _ =>
    Filter.Eventually.of_forall fun i => bd _ i) (Filter.Eventually.of_forall fun i => ?_)
  · apply integrable_count_iff.mpr
    simpa only [Real.norm_of_nonneg (w0 _)] using w2
  · unfold z
    by_cases e : Disjoint (U.sup i) X
    · simp only [if_pos e]
      exact tendsto_const_nhds
    · simp only [if_neg e]
      exact lim _ e

include f in
theorem Basis.total (X : Finset M.Cell) (G : ML M)
    (a : M.Hist) (b : ℕ → M.Hist) (lim : ∀ i, ¬ Disjoint (U.sup i) X →
      Tendsto (fun n => U.val i (b n) G 0) atTop (𝓝 (U.val i a G 0))) :
    Tendsto (fun n => U.on X 0 (b n) G) atTop (𝓝 (U.on X 0 a G)) :=
  series f.hc f.th.h1 f.st.c17 (fun i => (f.st.pot i).1) X G a b lim

open General
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
def Smooth (V : Pot (model g d J P hor)) :=
  ∀ i (Y : ℕ → Set ℝ) (a : Ret g d J) (b : ℕ → Ret g d J), (Tail Y)ᶜ.Countable →
    Approx (V.sup i) Y a b → ∀ G, Tendsto (fun n => V.val i (b n) G 0) atTop (𝓝 (V.val i a G 0))

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Basis.total
