/-
FH.E9_TwoCases. Packing estimates above and below the terminal threshold.
-/
import FH.E9_Decay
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

theorem step_decay (C : ℝ) : 1 ≤ (step₄ C)^2 * decay C := by
  have z := zero_lt_one.trans (step₄_gt C)
  have p : 4 ≤ step₄ C := by unfold step₄; linarith only [toll_one C]
  rw [decay,mul_sub,mul_one,pow_two,mul_assoc,mul_inv_cancel₀ z.ne',mul_one]
  nlinarith only [p]

theorem small_scale (hs : 0 < s) (h : (step₄ C ^ 2)^n ≤ R/s) :
    ((step₄ C)^n) ^ 2 * s^2 ≤ R^2*decay C^n := by
  have t := (le_div_iff₀ hs).mp h
  have q := one_le_pow₀ (n:=n) (step_decay C)
  rw [mul_pow] at q
  have e := decay_pos C
  have k : s ≤ R * decay C ^ n := by
    linarith only [mul_le_mul_of_nonneg_right q hs.le,
      mul_le_mul_of_nonneg_right t (pow_nonneg e.le n)]
  have z := step₄_gt C
  have hr := lt_of_lt_of_le (by positivity : 0 < (step₄ C ^ 2)^n * s) t
  rw [←pow_mul,Nat.mul_comm, pow_mul]
  linarith only [mul_le_mul_of_nonneg_right t hs.le,mul_le_mul_of_nonneg_left k hr.le]

theorem small_mass (b : Bounds R x C P) (hs : 0 < s) (h₀ : 0 < D₀)
    (h : (step₄ C ^ 2)^n ≤ R/s)
    (m : en (Qs s x) P ^2 ≤ D₀*s^3 *
      ((step₄ C^n * threshold C R x P)^2*(3*s)^3)) :
    en (Qs s x) P ^2 ≤ (27*D₀*(2048*C)^2) * (s/R)^4 * decay C^n * en (Qs R x) P ^2 := by
  have hr := b.pos
  let q := 27*D₀*(2048*C)^2*s^4/R^6*en (Qs R x) P^2
  have l := mul_le_mul_of_nonneg_left (small_scale hs h) (by unfold q;positivity : 0 ≤ q)
  refine m.trans ?_
  unfold q at l
  unfold threshold
  refine (le_of_eq ?_).trans (l.trans_eq ?_)
  · ring
  · field_simp

theorem large_mass (b : Bounds R x C P) (hs : 0 < s) (hd : 0 < D₀)
    (w : Packed x R s o P D₀) (hk : 0 ≤ K) (a : threshold C R x P ≤ K)
    (g : ∀ i, high P R (o i) (step₄ C ^ n * K) (3*s)) :
    en (Qs s x) P ^2 ≤ (1024*D₀*C) * (s/R)^4 * decay C^n * en (Qs R x) P ^2 := by
  have z := step₄_gt C
  have e := (stops_level b w.near hs (by positivity)
    (a.trans (le_mul_of_one_le_left hk (one_le_pow₀ z.le))) g).1
  have v := decay_pos C
  have j := (stop_decay b w.near hs hk a g).trans
    (mul_le_mul_of_nonneg_left b.mid (pow_nonneg v.le n))
  have l := (w.place hs e.second hd.le).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have r := b.pos
  apply le_of_mul_le_mul_left _ r
  refine (mul_le_mul_of_nonneg_right w.count (sq_nonneg _)).trans ?_
  rw [mul_assoc (128*s)]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 128*s)).trans_eq ?_
  field_simp
  ring

#print axioms small_mass
#print axioms large_mass
end FHE.Interior
