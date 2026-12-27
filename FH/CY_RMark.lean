/-
The increment estimate for arbitrary marks and arbitrary fields inside the disc.
-/
import FH.CY_RPrice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.R6.CN
open FH.RiskH.Prim FH.RiskH.Wire FH.RiskH.Charts FH.RiskH.Part FH.RiskH.General
open FH.HI
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}
  {hor : Bool} {b : FHG.Fld} {Φ : FHG.MPot} {y : Fld} {Ct ct Λ ρ₀ ρ₁ : ℝ}
attribute [local irreducible] FHG.cps

open FH.RiskH Inset

abbrev ordinaryΦ (s : Data) (b : FHG.Fld) (k : ℕ) :=
  FH.R6.prefB s.D s.b s.cst s.F s.q s.μ s.m k b s.g
abbrev periodicΦ (s : Data) (b : FHG.Fld) (n m : ℕ) [NeZero n] [NeZero m] (k : ℕ) :=
  FH.R6.prefTB s.D s.b s.cst s.F s.q s.μ s.m n m k b s.g
def Repeatable (s : Data) (b : FHG.Fld) (k : ℕ) :=
  ∀ i ≤ k, ∀ d J [NeZero d] [NeZero J], s.Period i d J →
    periodicΦ s b d J i = ordinaryΦ s b i

theorem increment (hv : s.Valid) {n : ℕ} [NeZero n] (hp : s.Period (k+1) n n)
    (prev : ∀ j < k+1, General.Good s j) (hn : 1 + (n : ℝ) ≤ 211 * s.c.ϱ * s.R k)
    (hy : ‖FH.W.cx b‖ ≤ disc s k) (ω : History) (M : FHG.Marks) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |periodicΦ s b n n (k+1) X ω M - periodicΦ s b n n k X ω M| ≤
      charge s.c * (xj s.c s.q.R₀ k * s.R k ^ 12) := by
  let β : Finset Cell → ℝ := fun X => if fits n n X then
    (Inset.budget s n n b.hor k (img n n X)).toReal else 0
  have ha (X : Finset Cell) : |periodicΦ s b n n (k+1) X ω M - periodicΦ s b n n k X ω M| ≤ β X := by
    unfold periodicΦ FH.R6.prefTB β
    by_cases h0 : s.g = 0 ∧ pinIn X ω
    · rw [if_pos h0,if_pos h0,sub_self,abs_zero]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0,if_neg h0]
    by_cases hf : fits n n X
    · rw [if_pos hf,if_pos hf,if_pos hf]
      exact valB_diff hv hp prev hy hf _ _
    · rw [if_neg hf,if_neg hf,if_neg hf,sub_self,abs_zero]
  have hb : ∑ X ∈ T, (1 + (FH.cdiam X : ℝ)) ^ 6 * β X ≤
      4 * (1 + (n:ℝ)) ^ 12 * xj s.c s.q.R₀ k :=
    fibre (prior hv hp b.hor false prev) (xj0 hv.hc hv.h1 k) le_rfl le_rfl z T ht
  refine le_trans (Finset.sum_le_sum fun X _ => (ha X).trans ?_) (hb.trans ?_)
  · exact le_mul_of_one_le_left ((abs_nonneg _).trans (ha X)) (one_le_pow₀ (by simp))
  calc
    _ ≤ 4 * (211 * s.c.ϱ * s.R k) ^ 12 * xj s.c s.q.R₀ k := by
      have := xj0 hv.hc hv.h1 k
      gcongr
    _ = _ := by unfold charge; ring



theorem all_marks (hv : s.Valid)
    (prev : ∀ j < k, FH.RiskH.General.Good s j)
    (hy : ‖FH.W.cx b‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k)
    (hrep : Repeatable s b k) (M : FHG.Marks) :
    Steps s.c s.q.R₀ (fun i X ω _ => ordinaryΦ s b i X ω M) k := by
  intro i hi ω z T ht
  let n := sid (s.R (i+1))
  obtain ⟨hn,he⟩ := sid_ge (s.R (i+1))
  have hp : s.Period (i+1) n n := ⟨he,he,hn,hn⟩
  dsimp only
  rw [← hrep (i+1) hi _ _ hp,← hrep _ hi.le _ _ (hp.lower hv (Nat.le_succ i))]
  exact increment hv hp (fun j hj => prev j (by omega)) (sid_bound hv.hc hv.h1 i)
    (hy.trans (del_mon (thin_ok hv.hc hv.hA) hv.h1 hi)) ω M z T ht

#print axioms all_marks
end FH.CY.GT
