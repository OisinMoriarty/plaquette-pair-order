/-
A dyadic cover capped at one eighth of the test width. Its total pressure fee is controlled at the original width.
-/
import FH.DT_Anchors
import FH.DT_OctFee
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Anchor
open Classical Net Oct Exam Inspect Squares
variable {m L i j k n a b : ℕ} [NeZero m] [NeZero L] {p : Pad} {t s : ℝ}
variable {x y : ZMod m} {u v : Spot} {h : THist} {c : Hues i} {P : Params}

def clear (m i : ℕ) (p : Pad) : Prop :=
  p.j+3 ≤ i ∧ Oct.clean {(m:ℝ)} {(m:ℝ)} {(m:ℝ)} p

def mesh (m i : ℕ) := leaves m i (clear m i)

theorem small (r : 3 ≤ i) (e : p ∈ mesh m i) : p.side ≤ size i := by
  have j : p.j ≤ i-3 := by
    rcases (leaf_allow e).2 with h|h
    · omega
    have := h.2.1
    omega
  exact Nat.pow_le_pow_right (by decide : 0 < 2) j

theorem thin (r : 3 ≤ i) (d : 2^i ≤ m) (e : p ∈ mesh m i) : ThinPiece m p.box := by
  have s := small r e
  have := eight r
  have t := p.pos
  change p.side < m ∧ p.side < m
  omega

theorem sparse (d : 2^i ≤ m) : Sparse m i (clear m i) 225 := by
  intro j a b
  by_cases h : j+3 ≤ i
  · have c : ({(m:ℝ)} : Finset ℝ).card * 2^i ≤ 25*m := by simp; omega
    have u := sparse_of_planes (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
      (Finset.mem_singleton_self _) c c c j a b
    simpa [bad,clear,cell,h] using u
  have u : ((bad m j (clear m i)).card:ℝ) ≤ (m:ℝ)^3 := by
    have k : (bad m j (clear m i)).card ≤ (space m).card := Finset.card_le_card (Finset.filter_subset ..)
    rw [card_space] at k
    exact_mod_cast k
  have t : (2:ℝ)^i ≤ 225 * (2:ℝ)^j := by
    refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i ≤ j+3)) ?_
    rw [pow_add,mul_comm]
    gcongr
    norm_num
  refine u.trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (m:ℝ)^3 by positivity)]

theorem mesh_bound (hσ : 0 < P.σ) (r : 8 ≤ i) (q : i ≤ Nat.log 2 m) :
    Partition.weightCost Pad.box (mesh m i) P.σ ≤ 512*225*Net.geom P.σ * Net.fee P m i :=
  fee_net (sparse (Net.size_le q)) (by norm_num) r hσ q

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.mesh_bound

