/-
FH.E9_Power. A uniform power gain for the regularized gradient on the inner half cube.
-/
import FH.E9_Exponent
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

def gainFactor (C H : ℝ) := Real.sqrt (packedC C H * (decay C)⁻¹)

theorem packed_growth (b : Bounds R x C P) (w : Packed x R s o P D₀) (hd : 0 < D₀)
    (hs : 0 < s) (hr : 64*s ≤ R)
    (he : 0 < ε) (a : decay C * (step₄ C^2)^(ε+ε) ≤ 1) :
    en (Qs s x) P ≤ gainFactor C D₀ * (s/R)^(2+ε) * en (Qs R x) P := by
  have r := b.pos
  have d := decay_pos C
  have z := step₄_gt C
  have v : 1 < step₄ C ^ 2 := one_lt_pow₀ z (by decide)
  obtain ⟨n,i,j⟩ := exists_nat_pow_near
    (show 1 ≤ R/s by rw [one_le_div hs];linarith) v
  have q := packedC_pos (zero_lt_one.trans_le b.cost) hd
  have p := pow_decay (by positivity) d (by positivity) a hs r j.le
  have l := en_nn (Qs R x) P
  unfold gainFactor
  apply le_of_sq_le_sq _ (by positivity)
  refine (packed_step b w hd hs hr i).trans ?_
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ packedC C D₀ * (s/R)^4))
    (sq_nonneg (en (Qs R x) P))
  refine h.trans_eq ?_
  rw [mul_pow _ (en _ _),mul_pow,Real.sq_sqrt (by positivity),
    Real.rpow_add (by positivity) ε ε,Real.rpow_add (by positivity) 2 ε,Real.rpow_two]
  ring

theorem Reverse.increase (h : Reverse U P C) (k : C ≤ K) : Reverse U P K :=
  fun {_ _} hs e => (h hs e).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right k (by positivity)) (sq_nonneg _))

theorem interior_box (h : Law C F A t L) (w : Solution (Qs R x) A u P)
    (hr : 0 < R) (k : Profiles K) :
    Bounds (R/2) x (max 1 (reverseC C K)) P ∧
    ∃ v, Solution (Qs (R/2) x) A v P ∧ ContinuousOn v (Qs (R/2) x) ∧
      Morrey (Qs (R/2) x) v P := by
  obtain ⟨a,l,g⟩ := exists_between (half_lt_self hr)
  obtain ⟨Y,Z,p,q⟩ := local_second w h g
  have r := (w.mono (box_sub g.le x)).weak
  obtain ⟨v,φ,b⟩ := local_pass r p (half_pos hr) l
  have d := (w.mono (box_sub (l.trans g).le x)).free
  have t₁ := q.mono (meas_Qs a x) (box_sub l.le x)
  have z : Reverse (Qs (R/2) x) P (reverseC C K) := reverse_four k h b t₁ d
  exact ⟨⟨half_pos hr,le_max_left _ _,b.weak.gr,b.strong,
    Reverse.increase z (le_max_right _ _)⟩,v,⟨b.weak,d⟩,b.cont,b.morrey⟩

#print axioms packed_growth
#print axioms interior_box
end FHE.Interior
