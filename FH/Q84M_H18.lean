/-
H18 only.  Uniform estimates for real or imaginary kernels deduced
from the two H.11 annular estimates and (H16), on the paths of HR_Path.
-/
import FH.Q84M_Ann
import FH.Q84M_Walk
import FH.Q84M_Times

open FH.HI FH.HR
noncomputable section
namespace FH.Q84M

/-- Only the two annular clauses of H.11 are used. -/
def Annular (ℓ : ℝ × ℝ → ℝ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : HI.Site L) (u : ℝ), PU p u →
    (∀ (x : HI.Site L) (j : Bool) (ρ : ℝ), 1 ≤ ρ →
      ∑ i : Link L, (if ρ ≤ 1 + dinf (i.1 - x) ∧ (1 + dinf (i.1 - x) : ℝ) < 2 * ρ then
        ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i (x + e1 L j)‖^2 else 0)
      ≤ (C * (ρ⁻¹ + u) * (1 + u^8 * ρ)^(-(K:ℤ)))^2) ∧
    (∀ (i : Link L) (ρ : ℝ), 1 ≤ ρ →
      ∑ e : Link L, (if ρ ≤ 1 + dinf (i.1 - e.1) ∧ (1 + dinf (i.1 - e.1) : ℝ) < 2 * ρ then
        ‖fker ℓ (u^8) p i e.snd - fker ℓ (u^8) p i e.fst‖^2 else 0)
      ≤ (C * (ρ⁻¹ + u) * (1 + u^8 * ρ)^(-(K:ℤ)))^2)

theorem annular_of_H11 {ℓ : ℝ × ℝ → ℝ} (h : H_11 ℓ) : Annular ℓ := by
  intro K
  obtain ⟨C, hc⟩ := h.1 K
  exact ⟨C, fun L nz ev p u hu => (hc L nz ev p u hu).2⟩

variable {L : ℕ} [NeZero L] {ℓ : ℝ × ℝ → ℝ}

/-- The real and imaginary part choices in HR.H_12. -/
def PartOf (ℓ : ℝ × ℝ → ℝ) (p : HI.Site L) (u : ℝ) (f : Link L → HI.Site L → ℝ) : Prop :=
  f = (fun e x => (fker ℓ (u^8) p e x).re) ∨ f = fun e x => (fker ℓ (u^8) p e x).im

theorem PartOf.diff {p : HI.Site L} {u : ℝ} {f : Link L → HI.Site L → ℝ}
    (hf : PartOf ℓ p u f) (e : Link L) (x y : HI.Site L) :
    |f e x - f e y| ≤ ‖fker ℓ (u^8) p e x - fker ℓ (u^8) p e y‖ := by
  rcases hf with rfl | rfl
  · exact Complex.abs_re_le_norm (_ - _)
  · exact Complex.abs_im_le_norm (_ - _)

/-- Both H18 conclusions for one cell. The second budget is the square root
of the same constant that bounds the first maximal norm per unit distance. -/
def H18Cell (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (k : ℕ) (Cs : ℝ) : Prop :=
  (∀ x y, Q.SupL2 (fun s t ω => Q.X Q.A (fun i => f i x - f i y) k s t ω)
    (Cs * dinf (x - y))) ∧
  ∀ i, Q.SupL2 (fun s t ω => Rt Q f d i k t ω - Rt Q f d i k s ω) (Real.sqrt Cs)

/-- A single localized maximal estimate suffices for both weight families.
The column result needs no conservation identity. -/
theorem max_of_annular (h : Annular ℓ) (q : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (f : Link L → HI.Site L → ℝ), PartOf ℓ p u f →
      ∀ (Q : HR.Path L) (k : ℕ) (F : Link L → ℕ → ℝ → Q.Ω → ℝ),
        MaxOn Q F k 1 50 B q →
        (∀ x y, XBound Q F k (fun i => f i x - f i y) (Cs * dinf (x - y))) ∧
        ∀ i, XBound Q F k (fun e => f i e.snd - f i e.fst) (Real.sqrt Cs) := by
  obtain ⟨K, S, hS⟩ := HY.h11_dyadic q
  obtain ⟨C, hC⟩ := h K
  let T := B * |C| * |S|
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨1 + 2 * T + T^2, by positivity, ?_⟩
  intro L nz ev p u hu f hf Q k F h16
  obtain ⟨hc, hr⟩ := hC L nz ev p u hu
  have hpu : 0 ≤ u ∧ u ≤ 1/2 := by
    rcases hu with ⟨-, hp, hu⟩ | ⟨-, rfl⟩
    · exact ⟨(le_max_of_le_left (abs_nonneg _)).trans hp, hu⟩
    · norm_num
  have hstep : ∀ x j, XBound Q F k (fun i => f i x - f i (x + e1 L j)) T := fun x j =>
    ann_to_X hpu.1 hpu.2 (K := K) (q := q) hS hB h16 (fun i => i.1 - x)
      (fun _ _ _ h => sub_left_injective h) _ _ (fun i => hf.diff i x (x + e1 L j)) (hc x j)
  constructor
  · intro x y
    exact (walk_X hT hstep x y).mono (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
  · intro i
    have hrow : XBound Q F k (fun e => f i e.snd - f i e.fst) T :=
      ann_to_X hpu.1 hpu.2 (K := K) (q := q) hS hB h16 (fun e => i.1 - e.1)
        (fun _ _ _ h => sub_right_injective h) _ _ (fun e => hf.diff i e.snd e.fst) (hr i)
    exact hrow.mono (Real.le_sqrt_of_sq_le (by linarith))

/-- H18 in the requested annular form. The constant is chosen before L,
the momentum, the path law and the real/imaginary choice. -/
theorem h18_of_annular (h : Annular ℓ) (q : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (f : Link L → HI.Site L → ℝ), PartOf ℓ p u f →
      ∀ (d : Link L → ℝ) (Q : HR.Path L) (k : ℕ),
        MaxOn Q Q.A k 1 50 B q → MaxOn Q Q.C k 1 50 B q →
        TimeInput Q k → H18Cell Q f d k Cs := by
  obtain ⟨Cs, hCs, hm⟩ := max_of_annular h q hB
  refine ⟨Cs, hCs, ?_⟩
  intro L nz ev p u hu f hf d Q k hA hC ht
  have hw := hm L ev p u hu f hf Q k
  exact ⟨(hw Q.A hA).1, fun i => osc_of_X ht f d i ((hw Q.C hC).2 i)⟩

/-- Both H18 estimates from HI.H_11 and (H16) on the radii and supports
actually used. This statement is conditional and makes no H19 claim. -/
theorem h18_of_H11 (h : H_11 ℓ) (q : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (f : Link L → HI.Site L → ℝ), PartOf ℓ p u f →
      ∀ (d : Link L → ℝ) (Q : HR.Path L) (k : ℕ),
        MaxOn Q Q.A k 1 50 B q → MaxOn Q Q.C k 1 50 B q →
        TimeInput Q k → H18Cell Q f d k Cs :=
  h18_of_annular (annular_of_H11 h) q hB

end FH.Q84M
#print axioms FH.Q84M.max_of_annular
#print axioms FH.Q84M.h18_of_annular
#print axioms FH.Q84M.h18_of_H11
