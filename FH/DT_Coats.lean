/-
A finite signed field approximates the face-independent truncated quadratic on any real current. The error is one over the square of the mesh scale.
-/
import FH.DT_Probes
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

variable {r : ℝ}

def tint (p : Coat i) := (if p.1 then (1:ℝ) else -1) * ((p.2.val:ℝ)/(2:ℝ)^i)

theorem tint_nn (p : Coat i) : |tint p| ≤ 1 := by
  have u : (p.2.val:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast Nat.le_of_lt_succ p.2.isLt
  unfold tint
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.2.val:ℝ)/(2:ℝ)^i)]
  have e : |if p.1 then (1:ℝ) else -1| = 1 := by split <;> norm_num
  rw [e,one_mul]
  exact (div_le_one (by positivity)).2 u

theorem magnitude (i : ℕ) {u : ℝ} (p : 0 ≤ u) :
    ∃ z : Fin (2^i+1),
      let t := (z.val:ℝ)/(2:ℝ)^i
      min (u^2) u ≤ 2*t*u-t^2 + 1/((2:ℝ)^i)^2 := by
  let n := (2:ℝ)^i
  have hn : 0 < n := by unfold n; positivity
  rcases le_total u 1 with h|h
  · let k := ⌊u*n⌋₊
    have fk : (k:ℝ) ≤ u*n := Nat.floor_le (by positivity)
    have uk : u*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have vk : k ≤ 2^i := by
      have b : (k:ℝ) ≤ (2:ℝ)^i := fk.trans (mul_le_of_le_one_left hn.le h)
      exact_mod_cast b
    refine ⟨⟨k,Nat.lt_succ_of_le vk⟩,?_⟩
    have le : (k:ℝ)/n ≤ u := (div_le_iff₀ hn).2 fk
    have d : u - (k:ℝ)/n ≤ 1/n := by
      rw [sub_le_iff_le_add,← add_div, le_div_iff₀ hn]
      linarith
    have s := sq_le_sq₀ (sub_nonneg.2 le) (by positivity : 0 ≤ 1/n) |>.2 d
    rw [div_pow,one_pow] at s
    refine (min_le_left (u^2) u).trans ?_
    change u^2 ≤ 2*((k:ℝ)/n)*u - ((k:ℝ)/n)^2 + 1/n^2
    linarith
  · refine ⟨⟨2^i,Nat.lt_succ_self _⟩,?_⟩
    refine (min_le_right (u^2) u).trans ?_
    simp only [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity : (2:ℝ)^i ≠ 0)]
    linarith [show 0 < 1/((2:ℝ)^i)^2 by positivity]

theorem shade (i : ℕ) (u : ℝ) :
    ∃ p : Coat i, hfun u ≤ 2*tint p*u - (tint p)^2 + 1/((2:ℝ)^i)^2 := by
  obtain ⟨z,h⟩ := magnitude i (abs_nonneg u)
  dsimp only at h
  rw [sq_abs] at h
  rcases le_total 0 u with e|e
  · refine ⟨(true,z),?_⟩
    simpa [hfun,tint,abs_of_nonneg e] using h
  · refine ⟨(false,z),?_⟩
    rw [abs_of_nonpos e] at h
    simp only [hfun,tint,abs_of_nonpos e,Bool.false_eq_true,if_false,neg_mul,one_mul,neg_sq]
    linarith

def levelField (r : ℝ) (p : Coat i) := 2*r*tint p

theorem field_le (hr : 0 < r) (u : 2*r ≤ 1) (p : Coat i) : |levelField r p| ≤ 1 := by
  rw [levelField,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r)]
  exact (mul_le_of_le_one_right (by positivity) (tint_nn _)).trans u

theorem choose_field (hr : 0 < r) (hk : 4*D*r ≤ 1) (i : ℕ) (x : ℝ) :
    ∃ p : Coat i,
      r*((2:ℝ)^i)^3*hfun (x/((2:ℝ)^i)^3) ≤
        levelField r p*x - D*((2:ℝ)^i)^3*(levelField r p)^2 + r*(2:ℝ)^i := by
  let n := (2:ℝ)^i
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨p,b⟩ := shade i (x/n^3)
  refine ⟨p,(mul_le_mul_of_nonneg_left b (by positivity)).trans ?_⟩
  have e : r*n^3 * (2*tint p*(x/n^3)-(tint p)^2 + 1/n^2) =
      levelField r p*x - r*n^3*(tint p)^2 + r*n := by
    unfold levelField
    field_simp
  have g := mul_le_mul_of_nonneg_right hk (show 0 ≤ r*n^3*(tint p)^2 by positivity)
  change r*n^3*(2*tint p*(x/n^3)-(tint p)^2+1/n^2) ≤
    levelField r p*x - D*n^3*(levelField r p)^2 + r*n
  rw [e]
  unfold levelField
  linarith
end Net
end FH.DT
#print axioms FH.DT.Net.choose_field

