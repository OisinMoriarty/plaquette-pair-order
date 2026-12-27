/-
All three interior measures can be evaluated using one law, including arbitrary exterior histories.
-/
import FH.CY_Density
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

theorem ker_probe (P : Params) (g0 : 0 ≤ g) (Q : Box)
    (G : Finset (MkB d J)) (e : ExB d J) {H : Hs d → ℝ≥0∞} (m : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q G e =
    ∫⁻ ω : HB d J, rate g Q J ω.1 * H ω.1 ∂kerC P 1 Q G e := by
  rw [ker_lint P g Q G e m]
  have h := ker_lint P 1 Q G e ((rate_meas (d:=d) (J:=J) g Q).mul m)
  refine Eq.trans ?_ h.symm
  split_ifs
  · refine tsum_congr fun c => lintegral_congr fun t => ?_
    simp only [Kf,density P g0]
    split_ifs
    · ring
    rfl
  rfl

theorem ker_coupled (P : Params) (g0 : 0 ≤ g) (Q : Box)
    (G : Finset (MkB d J)) (e : ExB d J) :
    kerC P g Q G e = (kerC P 1 Q G e).withDensity (fun ω => rate g Q J ω.1) := by
  ext s hs
  have ms := val_emb.measurableSet_image.mpr hs
  have pick : (fun ω : HB d J => ((Subtype.val '' s).indicator (1 : Hs d → ℝ≥0∞)) ω.1) =
      s.indicator (1 : HB d J → ℝ≥0∞) := by
    funext ω
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (Set.mem_image_of_mem _ h)];rfl
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (by rintro ⟨a,h1,h2⟩;exact h (Subtype.val_injective h2 ▸ h1))]
  have p := ker_probe P g0 Q G e (H:=(Subtype.val '' s).indicator 1) (measurable_one.indicator ms)
  have hm : Measurable fun ω : HB d J => rate g Q J ω.1 :=
    (rate_meas (d:=d) (J:=J) g Q).comp measurable_subtype_coe
  rw [←lintegral_indicator_one hs,←lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ hm
      (measurable_one.indicator hs),←pick]
  exact p

#print axioms ker_coupled
end FH.CY
