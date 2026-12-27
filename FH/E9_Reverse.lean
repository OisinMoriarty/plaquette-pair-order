/-
FH.E9_Reverse. Uniform reverse fourth-power inequality on every contained double cube.
-/
import FH.E9_Iterate4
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

theorem Morrey.cap (h : Morrey U u P) (hs : 0 < s) (e : Qs s x ⊆ U) :
    ∀ y ∈ Qs s x, |u y-u x| ≤ Real.sqrt (Real.sqrt (18874368*s*en₄ (Qs s x) P)) := by
  intro y hy
  have b := h e hy (box_mem.mpr (by rwa [dist_self] : dist x x < s))
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [←pow_mul]
  exact b

def reverseC (C K : ℝ) := 64 * 150994944 * coeff₈ C K ^2
theorem reverseC_pos (hc : 0 < C) (hk : 0 < K) : 0 < reverseC C K := by
  have b := coeff₈_pos hc hk
  unfold reverseC
  positivity

theorem reverse_scale (hr : 0 < ρ) (hs : ρ < R) (k : Profiles K)
    (h : Law C F A t L) (u₀ : Pass (Qs R x) φ u P Y)
    (p : Jac (Qs R x) (fun y => A (P y)) Z') (d : DivFree (Qs R x) (fun y => A (P y))) :
    en₄ (Qs ρ x) P ≤
      32 * (150994944 * coeff₈ C K ^2 * R * en (Qs R x) P ^ 2) / (R-ρ)^4 := by
  have w := coeff₈_pos h.data.Cpos k.1
  have u := hr.trans hs
  refine iteration₄ (g:=fun r => en₄ (Qs r x) P) (by positivity) hr hs
    (M:=en₄ (Qs R x) P) (fun _ _ hl => u₀.strong.mass (box_sub hl.le x)) ?_
  intro r a lr ra ar
  have q := lr.trans ra
  have e := box_sub ar.le x
  have z := scale₈ ra ar k h u₀ p d (Morrey.cap u₀.morrey q e)
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at z
  have l := en_mono u₀.weak.gr e
  refine z.trans ((young₄ q (en₄_nn _ _)).trans (add_le_add le_rfl ?_))
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left ar.le (by positivity))
      (pow_le_pow_left₀ (en_nn _ _) l 2) (sq_nonneg _) (by positivity)) (fourth_nn _)

def Reverse (U : Set V) (P : V → V) (H : ℝ) :=
  ∀ {s : ℝ} {x : V}, 0 < s → Qs (2*s) x ⊆ U →
    en₄ (Qs s x) P ≤ H / s^3 * en (Qs (2*s) x) P ^2

theorem reverse_four (k : Profiles K)
    (h : Law C F A t L) (u₀ : Pass (Qs R x) φ u P Y)
    (p : Jac (Qs R x) (fun y => A (P y)) Z') (d : DivFree (Qs R x) (fun y => A (P y))) :
    Reverse (Qs R x) P (reverseC C K) := by
  intro s y hs e
  have u := meas_Qs R x
  refine (reverse_scale hs (by linarith : s < 2*s) k h (u₀.mono u e)
    (p.mono u e) (d.mono u e)).trans_eq ?_
  rw [show 2*s-s = s by ring,reverseC]
  field_simp
  ring

#print axioms reverse_four
end FHE.Interior
