/-
The entropy of signed profiles on the separated boxes and of arbitrary subsets of candidate checkerboards is covered by the scale-dependent pressure error.
-/
import FH.DT_Separation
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

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

theorem bin_num (hi : i ≤ Nat.log 2 m) :
    (((m/2^i+1:ℕ):ℝ) * 2^i) ≤ 2 * (m:ℝ) := by
  have v := size_le hi
  have e := Nat.div_mul_le_self m (2^i)
  have b : (m / 2^i + 1) * 2^i ≤ 2*m := by rw [add_mul,one_mul]; omega
  exact_mod_cast b

theorem price_roots (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) (c : Colors i) :
    ((boxRoots m (binsT m) i c).card:ℝ) * ((2:ℝ)^i)^2 ≤ 16 * fee P m i := by
  have l : binsT m ≤ m := size_le le_rfl
  have b : (boxRoots m (binsT m) i c).card ≤ (m/2^i+1)^3 := by
    rw [pow_succ]
    exact (count_roots c).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right l) _))
  have v := pow_le_pow_left₀ (by positivity) (bin_num hi) 3
  rw [mul_pow,mul_pow] at v
  have z := fee_volume hσ hi
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^i by positivity)
  rw [mul_assoc,← pow_succ]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)).trans ?_
  rw [Nat.cast_pow]
  linarith

theorem price_flats (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) (c : Hues i) :
    ((flatRoots m (binsT m) i c).card:ℝ) ≤ 8 * fee P m i := by
  have l : binsT m ≤ m := size_le le_rfl
  have b := (count_flats (m:=m) (L:=binsT m) c).trans (Nat.mul_le_mul_left _ l)
  have v := pow_le_pow_left₀ (by positivity) (bin_num hi) 2
  rw [mul_pow,mul_pow] at v
  have z := fee_volume hσ hi
  apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^i)^2 by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm _ (m:ℝ)]
  have q := mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) m)
  have r : 0 ≤ fee P m i := (fee_pos hσ i).le
  have w := mul_le_mul_of_nonneg_left (size_one i)
    (show 0 ≤ (2:ℝ)^i * fee P m i by positivity)
  linarith

theorem fun_entropy [Fintype α] [DecidableEq α] [Fintype β]
    (u : (Fintype.card α:ℝ) * (Fintype.card β:ℝ) ≤ D*fee P m i) :
    Entropy P m i D (α → β) := by
  unfold Entropy
  rw [Fintype.card_fun,Nat.cast_pow]
  refine le_trans ?_ (Real.exp_le_exp.2 u)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Fintype.card β:ℝ)]) _

abbrev Coat (i : ℕ) := Bool × Fin (2^i+1)

theorem coat_entropy (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) (c : Colors i) :
    Entropy P m i 64 ((boxRoots m (binsT m) i c) → Coat i) := by
  refine fun_entropy (α:=boxRoots m (binsT m) i c) (β:=Coat i) ?_
  unfold Coat
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  have v := price_roots hσ hi c
  have q : (2:ℝ) * (2^i+1) ≤ 4*((2:ℝ)^i)^2 := by nlinarith [size_one i]
  refine le_trans (mul_le_mul_of_nonneg_left q (by positivity)) ?_
  linarith

theorem subset_entropy (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) (c : Hues i) :
    Entropy P m i 16 ((flatRoots m (binsT m) i c) → Bool) := by
  refine fun_entropy (α:=flatRoots m (binsT m) i c) (β:=Bool) ?_
  rw [Fintype.card_coe,Fintype.card_bool]
  push_cast
  linarith [price_flats hσ hi c]
end Net
end FH.DT
#print axioms FH.DT.Net.coat_entropy
#print axioms FH.DT.Net.subset_entropy

