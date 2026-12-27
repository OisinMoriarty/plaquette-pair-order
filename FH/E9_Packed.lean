/-
FH.E9_Packed. Every selected cube carries a lower bound on the fourth moment.
-/
import FH.E9_Separated
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}

def osc₄ (C K : ℝ) := 16*18874368*3*(oscC C K)^2

theorem osc₄_pos (hc : 0 < C) (hk : 0 < K) : 0 < osc₄ C K := by
  have b := oscC_pos hc hk
  unfold osc₄;positivity

structure Packed (x : V) (R s : ℝ) (o : Fin N → V) (P : V → V) (H : ℝ) : Prop where
  count : R ≤ 128*s*N
  near : ∀ i, dist (o i) x ≤ R/8
  apart : ∀ i j : Fin N, i ≠ j → Disjoint (Qs (3*s) (o i)) (Qs (3*s) (o j))
  lower : ∀ i, en (Qs s x) P ^2 ≤ H*s^3*en₄ (Qs (3*s) (o i)) P

theorem pack (hs : 0 < s) (b : 64*s ≤ R) (k : Profiles K)
    (h : Law C F A t L) (sol : Solution (Qs R x) A u P)
    (c : ContinuousOn u (Qs R x)) (u₀ : Morrey (Qs R x) u P)
    (e : 0 < en (Qs s x) P) :
    ∃ (N : ℕ) (o : Fin N → V), Packed x R s o P (osc₄ C K) := by
  obtain ⟨z,hz,v,hv,q,r⟩ := start_osc hs (by linarith) k h sol e
  have g : ∀ a, 4*s ≤ a → a+s ≤ R/8 → ∃ y ∈ Qs (a+s) x, y ∉ Qs a x ∧
      diff u v z/2 < diff u v y := by
    intro a ha p
    exact pushes (by linarith : a < a+s) (by linarith : ‖v‖+(a+s) < R) sol h c
      (box_sub (by linarith : 2*s ≤ a) x hz) (half_lt_self q)
  obtain ⟨n,o,w,a,l,m⟩ := row hs b _ g
  refine ⟨n,o,w,a,l,fun i => ?_⟩
  have sub : Qs (3*s) (o i) ⊆ Qs R x := box_in (by linarith only [a i,b,hs])
  have y : o i+v ∈ Qs (3*s) (o i) := by
    rw [box_mem,dist_eq_norm,add_sub_cancel_left]
    linarith
  have v₁ : (diff u v (o i))^4 ≤ 18874368 * (3*s) * en₄ (Qs (3*s) (o i)) P :=
    u₀ sub y (box_mem.mpr (by rw [dist_self];positivity))
  have l₁ := pow_le_pow_left₀ q.le (by linarith only [m i] : diff u v z ≤ 2*diff u v (o i)) 4
  have l₂ : diff u v z ^4 ≤ 16*18874368*(3*s)*en₄ (Qs (3*s) (o i)) P := by
    linarith only [l₁,v₁]
  refine (pow_le_pow_left₀ e.le r 2).trans ?_
  rw [mul_pow _ _ 2,←pow_mul]
  refine (mul_le_mul_of_nonneg_left l₂ (sq_nonneg _)).trans_eq ?_
  unfold osc₄
  ring

#print axioms pack
end FHE.Interior
