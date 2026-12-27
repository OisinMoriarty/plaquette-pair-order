/-
FH.E9_Threshold. Base threshold for the finite family of cubes.
-/
import FH.E9_Radius
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}
variable {r₁ r₂ : Fin N → ℝ} {I I' : Finset (Fin N)} {a₁ a₂ : ℝ}

def threshold (H R : ℝ) (x : V) (P : V → V) := 2048*H*en (Qs R x) P / R^3

structure Bounds (R : ℝ) (x : V) (H : ℝ) (P : V → V) : Prop where
  pos : 0 < R
  cost : 1 ≤ H
  first : L2v (Qs R x) P
  second : L4v (Qs R x) P
  rev : Reverse (Qs R x) P H

namespace Bounds
variable (b : Bounds R x C P)
include b

theorem mid :
    en₄ (Qs (R/2) x) P ≤ 8*C/R^3 * en (Qs R x) P^2 := by
  have a := b.rev (half_pos b.pos) (x:=x) (by rw [mul_div_cancel₀ _ two_ne_zero])
  rw [mul_div_cancel₀ _ two_ne_zero,div_pow,div_div_eq_mul_div] at a
  exact a.trans_eq (by ring)

theorem level :
    en₄ (Qs (R/2) x) P ≤ threshold C R x P ^2 * (R/64)^3 := by
  have t := b.pos
  have h := b.cost
  have c := zero_lt_one.trans_le h
  refine b.mid.trans ?_
  unfold threshold
  calc
    _ ≤ 16*C^2/R^3 * en (Qs R x) P^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
        (sq_nonneg _)
    _ = _ := by field_simp;ring

theorem small (d : dist y x ≤ R/8) (a : threshold C R x P ≤ K) (h : high P R y K s) :
    s < R/64 := by
  have t := b.pos
  have k := b.cost
  have z := en_nn (Qs R x) P
  have c := zero_lt_one.trans_le k
  have n : 0 ≤ threshold C R x P := by unfold threshold;positivity
  by_contra! g
  have e : Qs s y ⊆ Qs (R/2) x := box_in (by linarith only [d,h.1,t])
  have w := (b.second.mono (box_sub (half_le_self t.le) x)).mass e
  exact h.2.not_ge (w.trans (b.level.trans (mul_le_mul
    (pow_le_pow_left₀ n a 2) (pow_le_pow_left₀ (by positivity) g 3) (by positivity) (sq_nonneg _))))

end Bounds

structure SelectedRadius (R : ℝ) (P : V → V) (K : ℝ) (y : V) (s : ℝ) : Prop where
  pos : 0 < s
  small : s < R/64
  lower : K^2*s^3 ≤ en₄ (Qs s y) P
  upper : en₄ (Qs (8*s) y) P ≤ K^2*(8*s)^3

theorem selected_radius (b : Bounds R x C P) (d : dist y x ≤ R/8) (hs : 0 < s)
    (a : threshold C R x P ≤ K) (g : high P R y K (3*s)) :
    SelectedRadius R P K y (chosen P R y K hs) := by
  have i := chosen_high hs g
  have j := b.small d a i
  refine ⟨lt_of_lt_of_le (by positivity) (chosen_start _ _ _ _ hs),j,i.2.le,?_⟩
  by_contra! z
  exact chosen_low P R y K hs ⟨by linarith only [j,b.pos],z⟩

#print axioms selected_radius
end FHE.Interior
