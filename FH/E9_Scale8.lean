/-
FH.E9_Scale8. Scale invariant estimate before the iteration.
-/
import FH.E9_Local8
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

def Profiles (K : ℝ) :=
  0 < K ∧ ∀ {s R : ℝ}, s < R → ∀ x : V, Profile (R-s) K (cutoff s R x)

def coeff₈ (C K : ℝ) := 32*C * 4 * (9*K*(4*C)^2 + cost₈ C K)

theorem coeff₈_pos (hc : 0 < C) (hk : 0 < K) : 0 < coeff₈ C K := by
  have w := cost₈_pos hc hk
  unfold coeff₈
  positivity

theorem Law.energy (h : Law C F A t L) (hp : L2v U P) :
    en U (fun y => A (P y)) ≤ (4*C)^2*en U P := by
  rw [en,en,←integral_const_mul]
  exact integral_mono (h.apply₂ hp).isq (hp.isq.const_mul _) (fun y => h.size (P y))

theorem scale₈ (hr : ρ < s) (hs : s < R) (k : Profiles K)
    (h : Law C F A t L) (u₀ : Pass (Qs R x) φ u P Y)
    (p : Jac (Qs R x) (fun y => A (P y)) Z') (d : DivFree (Qs R x) (fun y => A (P y)))
    (b : ∀ y ∈ Qs s x, |u y-c| ≤ M) :
    en₄ (Qs ρ x) P ≤ coeff₈ C K * M^2 / (s-ρ)^2 * en (Qs s x) P := by
  let m := (ρ+s)/2
  have a : ρ < m := by unfold m;linarith
  have w : m < s := by unfold m;linarith
  have e := box_sub w.le x
  have i := u₀.weak.gr.mono (box_sub hs.le x)
  have hc := h.data.Cpos
  have hk := k.1
  have ck := cost₈_pos hc hk
  have l := local₈ a (w.trans hs) hk (k.2 a x) h u₀ p d (fun y hy => b y (e hy))
  have j := local_mu w hs p d (ae_mu u₀.weak h u₀.jac p hs) (k.2 w x)
  have r := j.trans (mul_le_mul_of_nonneg_left (h.energy i) (by positivity))
  have e₁ := mul_le_mul_of_nonneg_left r (sq_nonneg M)
  have e₂ := mul_le_mul_of_nonneg_left (en_mono i e)
    (by positivity : 0 ≤ cost₈ C K * M^2 / (m-ρ)^2)
  have v := l.trans (add_le_add e₁ e₂)
  rw [inv_mul_le_iff₀ (by positivity)] at v
  refine v.trans_eq ?_
  rw [show s-m = (s-ρ)/2 by unfold m;ring,show m-ρ = (s-ρ)/2 by unfold m;ring]
  unfold coeff₈
  simp only [div_pow,div_div_eq_mul_div]
  ring

#print axioms scale₈
end FHE.Interior
