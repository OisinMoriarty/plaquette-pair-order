/- (H18) estimates in H.12 for the fixed cutoff. This is conditional on the
   localized maximal estimates. Only the second estimate uses conservation. -/
import FH.Q84K_H11
import FH.Q84M_H18

open FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.Q84

/-- The two conclusions can be used independently. A and C each need only
    their own localized maximal estimate. The common constant is chosen
    before the torus, p, u, real or imaginary choice, path and cell. -/
theorem H18_separate (q : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (f : Link L → HI.Site L → ℝ),
      PartOf HY.prof p u f → ∀ (Q : HR.Path L) (k : ℕ),
      (MaxOn Q Q.A k 1 50 B q → ∀ x y, Q.SupL2
        (fun s t ω => Q.X Q.A (fun i => f i x - f i y) k s t ω) (Cs * dinf (x - y))) ∧
      (MaxOn Q Q.C k 1 50 B q → TimeInput Q k → ∀ (d : Link L → ℝ) (i : Link L),
        Q.SupL2 (fun s t ω => Rt Q f d i k t ω - Rt Q f d i k s ω) (Real.sqrt Cs)) := by
  obtain ⟨Cs, hCs, h⟩ := max_of_annular (annular_of_H11 H_11_prof) q hB
  refine ⟨Cs, hCs, fun L _ ev p u hp f hf Q k => ?_⟩
  have hm := h L ev p u hp f hf Q k
  exact ⟨fun hA => (hm Q.A hA).1,
    fun hC ht d i => osc_of_X ht f d i ((hm Q.C hC).2 i)⟩

/-- The (H18) conjunct of HR.H_12 at one cell, with arbitrary offsets.
    The two MaxOn premises are (H16) on the supports and radii used.
    TimeInput is supplied by simultaneous conservation or by HR.H_8b with
    almost surely right-continuous B. -/
theorem H18_prof (q : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (f : Link L → HI.Site L → ℝ),
      PartOf HY.prof p u f → ∀ (d : Link L → ℝ) (Q : HR.Path L) (k : ℕ),
      MaxOn Q Q.A k 1 50 B q → MaxOn Q Q.C k 1 50 B q → TimeInput Q k →
      H18Cell Q f d k Cs :=
  h18_of_H11 H_11_prof q hB

end FH.Q84

#print axioms FH.Q84.H18_separate
#print axioms FH.Q84.H18_prof
