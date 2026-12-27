/-
  A terminal depth comparable to the patch width has the desired mean energy directly from the volume estimate.
-/
import FH.SH_TData
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

namespace Patch
variable (H : Patch) {d : Depth}

theorem test_unit (F : Field) : Unit (H.test F) := H.test_le F

theorem broad (h : Data μ S F H.r δ A B σ) (hs : σ ≤ 1)
    (hd : H.r ≤ C * (2:ℝ)^H.m) (hc : 32*C*δ ≤ 1) (he : Unit e) :
    Uniform μ S e (mix X (2^H.m) (H.raw F)) (H.r^2/4) (H.r^2*(8*C*rate A B σ H.r)) := by
  let N := ⌈H.r⌉₊
  have hr := H.pos
  have hN : H.r ≤ (N:ℝ) := Nat.le_ceil _
  have hp : 0 < (N:ℝ) := hr.trans_le hN
  have hn : 0 < N := by exact_mod_cast hp
  have hu : (N:ℝ) ≤ 2*H.r := by linarith [Nat.ceil_lt_add_one hr.le,H.one]
  have h₀ : 2^H.m ≤ 2*N := by
    have ht : (2:ℝ)^H.m ≤ 2*N := by linarith [H.top]
    exact_mod_cast ht
  have h₁ : H.a ≤ 2*N := by
    have ht : (H.a:ℝ) ≤ 2*N := by linarith [H.left]
    exact_mod_cast ht
  have h₂ : H.b ≤ 2*N := by
    have ht : (H.b:ℝ) ≤ 2*N := by linarith [H.right]
    exact_mod_cast ht
  have t := (h.normal e he N hn hu _ _ _ h₀ h₁ h₂).mul (by positivity : 0 ≤ ((2^H.m:ℕ):ℝ)⁻¹)
  have hk : (2^H.m:ℝ)⁻¹ * (N:ℝ)^3 ≤ 8*C*H.r^2 := by
    rw [←div_eq_inv_mul,div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ hp.le hu 3).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg H.r)]
  refine t.bound ?_ ?_
  · push_cast
    rw [←mul_assoc,mul_comm _ δ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hk h.fine.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg H.r)])
  · push_cast
    have hc' : 0 ≤ C := nonneg_of_mul_nonneg_left (hr.le.trans hd) (by positivity)
    have hh : rate A B σ N ≤ rate A B σ H.r := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hN (sub_nonpos.mpr hs)) h.nnB)
    have h₁ := h.nnA
    have h₂ := h.nnB
    rw [←mul_assoc]
    exact (mul_le_mul hk hh (by unfold rate;positivity) (by positivity)).trans_eq (by ring)

end Patch

#print axioms Patch.broad
end FH.QG.SH.MF.Tr
