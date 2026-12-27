/-
A bounded coloring of the finite periods separates nearby anchors despite the seam. The number and size of color classes are controlled separately.
-/
import FH.DT_Covers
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

abbrev Ink (i : ℕ) := Bool × Fin (4 * 2^i + 1)
abbrev Colors (i : ℕ) := (Ink i × Ink i) × Ink i
abbrev Hues (i : ℕ) := Ink i × Ink i

def ink (i : ℕ) (x : ZMod m) : Ink i :=
  (decide (x.val < m/2), ⟨x.val % (4 * 2^i + 1), Nat.mod_lt _ (by positivity)⟩)
def color (i : ℕ) (z : Grid m L) : Colors i := ((ink i z.1.1,ink i z.1.2),ink i z.2)
def hue (i : ℕ) (z : Grid m L) : Hues i := (ink i z.1.1,ink i z.1.2)

theorem ink_count (i : ℕ) : (Fintype.card (Ink i):ℝ) ≤ 10 * (2:ℝ)^i := by
  simp only [Ink,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one]
  linarith [size_one i]

theorem color_count (i : ℕ) : (Fintype.card (Colors i):ℝ) ≤ 1000 * ((2:ℝ)^i)^3 := by
  unfold Colors
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← sq,← pow_succ]
  exact (pow_le_pow_left₀ (by positivity) (ink_count i) _).trans_eq (by ring)

theorem hue_count (i : ℕ) : (Fintype.card (Hues i):ℝ) ≤ 100 * ((2:ℝ)^i)^2 := by
  unfold Hues
  rw [Fintype.card_prod,Nat.cast_mul,← sq]
  exact (pow_le_pow_left₀ (by positivity) (ink_count i) _).trans_eq (by ring)

theorem ink_entropy (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) : Entropy P m i 10 (Ink i) := by
  apply entropy_bound
  exact (ink_count i).trans (mul_le_mul_of_nonneg_left
    ((show (2:ℝ)^i ≤ m by exact_mod_cast size_le hi).trans (fee_side hσ i)) (by norm_num))

theorem hue_entropy (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) : Entropy P m i 20 (Hues i) := by
  simpa only [show (10:ℝ)+10=20 by norm_num] using (ink_entropy hσ hi).product (ink_entropy hσ hi)
theorem color_entropy (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) : Entropy P m i 30 (Colors i) := by
  simpa only [show (20:ℝ)+10=30 by norm_num] using (hue_entropy hσ hi).product (ink_entropy hσ hi)

theorem ink_gap {x y : ZMod m} (c : ink i x = ink i y) (e : x.val < y.val) :
    x.val + 4 * 2^i < y.val ∧ y.val + 4 * 2^i < x.val + m := by
  have g : x.val % (4 * 2^i + 1) = y.val % (4 * 2^i + 1) :=
    congrArg (fun a : Ink i => a.2.val) c
  have d : x.val < m/2 ↔ y.val < m/2 := by
    have h := congrArg Prod.fst c
    simpa [ink] using h
  have z := Nat.mod_add_div x.val (4 * 2^i + 1)
  have w := Nat.mod_add_div y.val (4 * 2^i + 1)
  have q : x.val / (4 * 2^i + 1) < y.val / (4 * 2^i + 1) := by
    by_contra! k
    have u := Nat.mul_le_mul_left (4 * 2^i + 1) k
    omega
  have u := Nat.mul_le_mul_left (4 * 2^i + 1) q
  simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at u
  have h := y.val_lt
  omega

theorem ink_index (i : ℕ) (x : ZMod m) : x.val / (4 * 2^i + 1) < m/(2^i)+1 := by
  apply Nat.lt_succ_of_le
  exact le_trans (Nat.div_le_div_left (by omega : 2^i ≤ 4 * 2^i + 1) (by positivity))
    (Nat.div_le_div_right x.val_lt.le)

def number (i : ℕ) (x : ZMod m) : Fin (m/(2^i)+1) := ⟨_,ink_index i x⟩

theorem ink_inj {x y : ZMod m} (c : ink i x = ink i y) (d : number i x = number i y) : x = y := by
  have g : x.val % (4 * 2^i + 1) = y.val % (4 * 2^i + 1) :=
    congrArg (fun a : Ink i => a.2.val) c
  have u : x.val / (4 * 2^i + 1) = y.val / (4 * 2^i + 1) := congrArg Fin.val d
  have v := Nat.mod_add_div x.val (4 * 2^i + 1)
  rw [g,u,Nat.mod_add_div] at v
  exact ZMod.val_injective m v.symm

def segment {α β : Type} [Fintype α] [DecidableEq β] (g : α → β) (c : β) :=
  Finset.univ.filter (fun x => g x = c)

theorem segment_le [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    (g : α → β) (f : α → ℝ) :
    ∃ c, ∑ x, f x ≤ (Fintype.card β:ℝ) * ∑ x ∈ segment g c, f x := by
  obtain ⟨c,_,max⟩ := Finset.exists_max_image Finset.univ (fun b => ∑ x ∈ segment g b, f x)
    Finset.univ_nonempty
  refine ⟨c,?_⟩
  rw [← Finset.sum_fiberwise _ g]
  refine (Finset.sum_le_sum max).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
end Net
end FH.DT
#print axioms FH.DT.Net.ink_gap
#print axioms FH.DT.Net.ink_inj
#print axioms FH.DT.Net.segment_le

