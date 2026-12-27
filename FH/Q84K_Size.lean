/- A forward difference uses only two translates of the preceding support.
   This gives a period-independent bound valid even for stencils which wrap. -/
import FH.Q84K_Bands

open FH.HI FH.HR FH.HX
open scoped ComplexConjugate
noncomputable section
namespace FH.Q84
variable {L : ℕ} [NeZero L]

def samples (f : HI.Site L → ℂ) := Finset.univ.filter fun q => f q ≠ 0

lemma samples_mem {q : HI.Site L} {f : HI.Site L → ℂ} :
    q ∈ samples f ↔ f q ≠ 0 := by simp [samples]

lemma samples_shift (v : HI.Site L) (f : HI.Site L → ℂ) :
    (samples (fun q => f (q + v))).card ≤ (samples f).card := by
  refine Finset.card_le_card_of_injOn (fun q => q + v) ?_ (Equiv.addRight v).injective.injOn
  intro q hq
  exact samples_mem.mpr ((samples_mem (f := fun z => f (z + v)) (q := q)).mp hq)

theorem samples_fd (v : HI.Site L) (n : ℕ) (f : HI.Site L → ℂ) :
    (samples (fd v n f)).card ≤ 2^n * (samples f).card := by
  induction n with
  | zero => simp [fd]
  | succ n ih =>
    let g := fd v n f
    have ss : samples (fd v (n+1) f) ⊆ samples (fun q => g (q + v)) ∪ samples g := by
      intro q hq
      rw [Finset.mem_union, samples_mem, samples_mem]
      by_contra! hz
      change g (q + v) = 0 ∧ g q = 0 at hz
      have hh : g (q + v) - g q ≠ 0 := samples_mem.mp hq
      exact hh (by rw [hz.1, hz.2, sub_self])
    refine (Finset.card_le_card ss).trans ((Finset.card_union_le _ _).trans ?_)
    rw [pow_succ', mul_assoc, two_mul]
    exact Nat.add_le_add ((samples_shift v g).trans ih) ih

lemma four_size (f : HI.Site L → ℂ) (y : HI.Site L) {A : ℝ} (h : ∀ q, ‖f q‖ ≤ A) :
    ‖four f y‖ ≤ (Nn L)⁻¹ * ((samples f).card * A) := by
  have hs : ∑ q ∈ samples f, f q * HI.chi q y = ∑ q, f q * HI.chi q y := by
    apply Finset.sum_filter_of_ne
    intro q _ hq hf
    exact hq (by rw [hf, zero_mul])
  rw [four, norm_mul, nNi, ← hs]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Nn_pos.le)
  calc ‖∑ q ∈ samples f, f q * HI.chi q y‖ ≤ ∑ _q ∈ samples f, A := by
         refine norm_sum_le_of_le _ fun q _ => ?_
         rw [norm_mul, chi_n1, mul_one]
         exact h q
       _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma amp_scale {s : ℝ} (hs : 0 < s) (d : Option Bool) :
    s^2 * amp d s = s^(deg d) := by
  cases d with
  | none => change s^2 * s⁻¹ = s^1; field_simp
  | some j => exact mul_one _

/-- Unweighted grid sum estimate at each order. Includes order zero. -/
theorem band_fd_size (hc : CountBands) (hm : SmoothBands) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : ℕ) [NeZero L] (top : Bool) (s t : ℝ),
      Band top s t → ∀ (b : Bool) (d : Option Bool) (j : Bool) (y : HI.Site L),
      ‖four (fd (e1 L j) n (piece top s t b d)) y‖ ≤
        A * s^(deg d) * (2 * Real.pi / L / s)^n := by
  obtain ⟨C, hC, h⟩ := hm n
  refine ⟨2^n * 32 * C, by positivity, fun L _ top s t H b d j y => ?_⟩
  let f : HI.Site L → ℂ := piece top s t b d
  have hs := H.1
  have hN : 0 < Nn L := Nn_pos
  have cr : ((samples (fd (e1 L j) n f)).card : ℝ) ≤ 2^n * (32 * s^2 * Nn L) := by
    have k := Nat.cast_le (α := ℝ) |>.mpr (samples_fd (e1 L j) n f)
    push_cast at k
    exact k.trans (mul_le_mul_of_nonneg_left (hc L top s t H b d) (by positivity))
  have ha : 0 ≤ amp d s := by unfold amp; split <;> positivity
  refine (four_size _ _ (h L top s t H b d j)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cr (by positivity)) (inv_nonneg.mpr hN.le)).trans (le_of_eq ?_)
  rw [← amp_scale hs]
  field_simp

end FH.Q84

#print axioms FH.Q84.samples_fd
#print axioms FH.Q84.band_fd_size
