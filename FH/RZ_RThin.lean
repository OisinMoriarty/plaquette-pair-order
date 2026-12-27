/-
FH/CY_RThin for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
Through-cell sums for every field and mark list, without conditions on ambient histories.
-/
import FH.RZ_RMark
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.R6.CN
open FH.RiskH.Prim FH.RiskH.Wire FH.RiskH.Charts FH.RiskH.Part FH.RiskH.NP.Part FH.RiskH.NP.General
open FH.HI
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}
  {hor : Bool} {b : FHG.Fld} {Φ : FHG.MPot} {y : Fld} {Ct ct Λ ρ₀ ρ₁ : ℝ}
attribute [local irreducible] FHG.cps

open FH.RiskH
open FH.RiskH.Inset

variable {c : Cst} {R₀ : ℝ} {Ψ : ℕ → FHG.MPot}
theorem very_small (hc : c.Ok) (h1 : 1 ≤ R₀) (hs : 4096 * charge c * c.C4 ≤ R₀)
    (hzero : ∀ X ω, Ψ 0 X ω [] = 0) (hstep : Steps c R₀ Ψ k)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |Ψ k X ω []| ≤ 1 / 2048 := by
  have aux : ∑ X ∈ T, |Ψ k X ω []| ≤
      charge c * ∑ i ∈ Finset.range k, xj c R₀ i * c.Rj R₀ i ^ 12 := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add]
      have ho := ih (fun i hi => hstep i (by omega))
      have hn := hstep k k.lt_succ_self ω z T ht
      refine le_trans ?_ (add_le_add ho hn)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun X _ => ?_
      exact le_trans (le_of_eq (by congr 1; ring : |Ψ (k+1) X ω []| =
        |Ψ k X ω [] + (Ψ (k+1) X ω [] - Ψ k X ω [])|)) (abs_add_le _ _)
  have hc0 : 0 ≤ charge c := by unfold charge; positivity
  have hpos : 0 < R₀ := by linarith
  refine aux.trans ((mul_le_mul_of_nonneg_left (Tj12_le hc h1 k) hc0).trans ?_)
  field_simp
  linarith


theorem thin_through (hv : s.Valid)
    (prev : ∀ j < k, FH.RiskH.NP.General.Good s j)
    (hy : ‖FH.W.cx b‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k)
    (hrep : Repeatable s b k)
    (hR : 4096*charge s.c*s.c.C4 ≤ s.q.R₀) (d J : ℕ) :
    Thin d J (ordinaryΦ s b k) := by
  intro h M z T ht _
  exact very_small hv.hc hv.h1 hR (fun _ _ => FH.R6.prefB_zero ..)
    (all_marks hv prev hy hrep M) h z T ht

theorem wide (hc : c.Ok) {A : ℝ} (hA : 0 ≤ A) :
    (thin c A).del R₀ k ≤ c.del R₀ k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    change c.cs / (FH.R5.Csh { c with Clow := A } + 1) / c.Rj R₀ k ^ 10 ≤
      c.cs / c.Rj R₀ k ^ 10
    refine div_le_div_of_nonneg_right (div_le_self hc.s.1.le ?_) (even_two.mul_right 5 |>.pow_nonneg _)
    change 1 ≤ c.Cn + A + 8*c.Cv + 1
    linarith [hc.pos.1,hc.v]

#print axioms thin_through
#print axioms wide
end FH.RZ.GT
