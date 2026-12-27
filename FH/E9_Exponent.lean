/-
FH.E9_Exponent. Conversion from the discrete level count to a uniform positive exponent.
-/
import FH.E9_TwoCases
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

theorem good_exponent (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ decay C * (step₄ C^2)^(ε+ε) ≤ 1 := by
  have h := zero_lt_one.trans (step₄_gt C)
  have c : Continuous fun r : ℝ => decay C * (step₄ C^2)^(r+r) :=
    continuous_const.mul ((Real.continuous_const_rpow (by positivity)).comp
      (continuous_id.add continuous_id))
  have a := c.continuousAt (x:=0)
  have e : ∀ᶠ ε : ℝ in 𝓝[>] 0, decay C * (step₄ C^2)^(ε+ε) < 1 :=
    (a.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [add_zero,Real.rpow_zero,mul_one];exact decay_lt _))
  exact ((eventually_mem_nhdsWithin.and e).mono fun _ z => And.intro z.1 z.2.le).exists

theorem pow_decay (hc : 0 < C) (hd : 0 < δ) (he : 0 < ε) (h : δ*C^ε ≤ 1)
    (hs : 0 < s) (hr : 0 < R) (l : R/s ≤ C^(n+1)) :
    δ^n ≤ δ⁻¹ * (s/R)^ε := by
  have b := Real.rpow_le_rpow (by positivity) l he.le
  rw [← Real.rpow_natCast_mul hc.le,mul_comm ((n+1:ℕ):ℝ),Real.rpow_mul_natCast hc.le] at b
  have t := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ δ^(n+1))).trans
    ((mul_pow δ (C^ε) (n+1)).symm.le.trans
      (pow_le_one₀ (by positivity) h))
  rw [show s/R = (R/s)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
    ←mul_inv,←one_div,le_div_iff₀ (by positivity)]
  rw [pow_succ] at t
  linarith only [t]

def packedC (C D : ℝ) := 27*D*(2048*C)^2 + 1024*D*C

theorem packedC_pos (hc : 0 < C) (hd : 0 < D₀) : 0 < packedC C D₀ :=
  add_pos (by positivity) (by positivity)

theorem packed_step (b : Bounds R x C P) (w : Packed x R s o P D₀) (hd : 0 < D₀)
    (hs : 0 < s) (hr : 64*s ≤ R) (h : (step₄ C^2)^n ≤ R/s) :
    en (Qs s x) P ^2 ≤ packedC C D₀ * (s/R)^4 * decay C ^ n * en (Qs R x) P ^2 := by
  let k := threshold C R x P
  have e := en_nn (Qs R x) P
  have l := zero_lt_one.trans_le b.cost
  have r := b.pos
  have t : 0 ≤ k := by unfold k threshold; positivity
  have p := decay_pos C
  unfold packedC
  by_cases f : ∀ i, high P R (o i) (step₄ C ^ n * k) (3*s)
  · refine (large_mass b hs hd w t le_rfl f).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · push Not at f
    obtain ⟨i,hi⟩ := f
    have z : en₄ (Qs (3*s) (o i)) P ≤ (step₄ C ^ n * k)^2*(3*s)^3 :=
      le_of_not_gt fun a => hi ⟨by linarith,a⟩
    refine (small_mass b hs hd h ((w.lower i).trans
      (mul_le_mul_of_nonneg_left z (by positivity)))).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)

#print axioms packed_step
end FHE.Interior
