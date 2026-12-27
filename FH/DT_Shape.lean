/-
Deterministic trace and bad-tile implications of the two normalized dyadic sums.
-/
import FH.DT_Levels
import FH.DT_Budget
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

open Classical

def levels (P : Params) (d : ℝ) := Finset.range (lastLevel P.B d + 1)
def tx (P : Params) (m : ℕ) (hm : 0 < m) (CH T : ℝ) : Test := fun y h =>
  ∑ j ∈ levels P m, er ((CH*T)⁻¹) * cutX m hm (trL P (rj m j) j) y h
def bx (P : Params) (m : ℕ) (hm : 0 < m) (T : ℝ) : Test := fun y h =>
  ∑ j ∈ levels P m, er ((quota P.σ m T (rj m j))⁻¹) * cutX m hm (bdL P (rj m j) j) y h

variable {P : Params} {m : ℕ} {hm : 0 < m} {T CH : ℝ} {Q : Box} {lam : Record}

theorem jm_tx : JM (tx P m hm CH T) := by
  intro p w n ev
  unfold tx
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (jm_tr _ _ _ _)
theorem jm_bx : JM (bx P m hm T) := by
  intro p w n ev
  unfold bx
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (jm_bd _ _ _ _)

theorem small_cost {V x : ℝ} (hv : 0 < V) (h : er V⁻¹ * er x < 1) : x < V := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
    ← div_eq_inv_mul,div_lt_one hv] at h
  exact h

theorem level_sum {s : Finset ℕ} {f q : ℕ → ℝ} {V : ℝ}
    (hv : 0 < V) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hq : ∀ i ∈ s, f i = 0 ∨ q i = V) (h : (∑ i ∈ s, er (q i)⁻¹ * er (f i)) < 1) :
    ∑ i ∈ s, f i ≤ V := by
  apply le_of_lt
  apply small_cost hv
  rw [ENNReal.ofReal_sum_of_nonneg hf,Finset.mul_sum]
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi => ?_) h
  rcases hq i hi with a|a <;> simp [a]

theorem tiles_eq (P : Params) (Q : Box) (f : Tile → ℝ) :
    ∑ U ∈ allTiles P.B Q, f U = ∑ j ∈ levels P Q.s, ∑ U ∈ tilesAt j, f U := by
  exact Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.2 fun U h1 h2 =>
    hij ((mem_tilesAt_D.1 h1).1.symm.trans (mem_tilesAt_D.1 h2).1))

theorem tx_small {y : Site × ℝ} {h : THist} (hc : 0 < CH*T) (ht : tx P m hm CH T y h < 1) :
    let Q := cutBox m hm y
    let lam := cutRec m y h
    ∑ U ∈ allTiles P.B Q, U.width Q ^ 3 * hfun (flux P Q lam U / U.width Q ^ 2) ≤ CH*T := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp only
  rw [tiles_eq]
  refine le_trans (le_of_eq ?_) (level_sum (s := levels P m) (q := fun _ => CH*T)
    (f := fun j => trL P (rj m j) j (cutBox m hm y) (cutRec m y h)) hc
    (fun i _ => trL_nn (by unfold rj; positivity)) (fun _ _ => Or.inr rfl) ht)
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun U hU => by
    rw [level_width hU]; rfl

theorem bx_small {y : Site × ℝ} {h : THist} (hT : 0 < T) (hb : bx P m hm T y h < 1) :
    let Q := cutBox m hm y
    let lam := cutRec m y h
    (∀ U ∈ allTiles P.B Q, Bad P P.h₀ Q lam U → U.width Q < (m : ℝ) ^ (1 - 14*P.σ)) ∧
    ∑ U ∈ (allTiles P.B Q).filter (Bad P P.h₀ Q lam), U.width Q ^ 3 ≤ (m : ℝ)^(-(9*P.σ))*T := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  let Q := cutBox m hm y
  let lam := cutRec m y h
  let B := fun j => bdL P (rj m j) j Q lam
  let q := fun j => quota P.σ m T (rj m j)
  change (∑ j ∈ levels P m, er (q j)⁻¹ * er (B j)) < 1 at hb
  have sm : ∀ j ∈ levels P m, (m : ℝ)^(zeta P.σ) ≤ rj m j → ∀ U ∈ tilesAt j, ¬ Bad P P.h₀ Q lam U := by
    intro j hj hr U hU bad
    have u := small_cost (V := q j) (x := B j) (quota_pos d0 hT (by unfold rj; positivity))
      (lt_of_le_of_lt (Finset.single_le_sum (f := fun k => er (q k)⁻¹ * er (B k)) (fun _ _ => zero_le _) hj) hb)
    have l : (rj m j)^3 ≤ B j := by
      have b0 := Finset.single_le_sum (f := fun W => if Bad P P.h₀ Q lam W then (rj m j)^3 else 0)
        (fun _ _ => by dsimp only; unfold rj; split <;> positivity) hU
      dsimp only at b0
      rw [if_pos bad] at b0
      exact b0
    unfold q quota at u
    rw [if_pos hr] at u
    exact not_lt_of_ge l u
  constructor
  · intro U hU bad
    obtain ⟨j,hj,hU⟩ := Finset.mem_biUnion.1 hU
    rw [level_width hU]
    exact lt_of_not_ge fun x => sm j hj x U hU bad
  · dsimp only
    rw [Finset.sum_filter,tiles_eq]
    refine le_trans (le_of_eq ?_) (level_sum (s := levels P m) (q := q) (f := B)
      (show 0 < (m : ℝ)^(-(9*P.σ))*T by positivity)
      (fun _ _ => bdL_nn (by unfold rj; positivity)) ?_ hb)
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun U hU => by rw [level_width hU]; rfl
    · intro j hj
      by_cases hr : (m : ℝ)^(zeta P.σ) ≤ rj m j
      · exact Or.inl (Finset.sum_eq_zero (fun U hU => if_neg (sm j hj hr U hU)))
      · exact Or.inr (if_neg hr)

end FH.DT
#print axioms FH.DT.tx_small
#print axioms FH.DT.bx_small

