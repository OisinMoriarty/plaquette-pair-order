/- Shared Fourier conventions for H.11.  Directions are those of HI.e1. -/
import FH.HY_Prof
import FH.HX_TZA

open FH.HI
open scoped ComplexConjugate
noncomputable section
namespace FH.Q84
variable {L : ℕ} [NeZero L]

/-- Raw scaled profile, including at the origin. Only positive scales are used. -/
def cut (s : ℝ) (q : HI.Site L) : ℝ := HY.prof (pj q false / s, pj q true / s)

/-- The top band has outer cutoff 1. All other bands use comparable radii. -/
def Band (top : Bool) (s t : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ s / 2 ≤ t ∧ t ≤ s ∧ (top = true → s = 1)

def window (top : Bool) (s t : ℝ) (q : HI.Site L) : ℝ :=
  (if top then 1 else cut s q) - cut t q

/-- None is the kernel itself. Some j gives the forward difference in x. -/
def adj (d : Option Bool) (q : HI.Site L) : ℂ :=
  match d with
  | none => 1
  | some j => conj (chi q (e1 L j)) - 1

def symbol (b : Bool) (d : Option Bool) (q : HI.Site L) : ℂ :=
  (1 - chi q (e1 L b)) * adj d q / (kap2 q : ℂ)

def piece (top : Bool) (s t : ℝ) (b : Bool) (d : Option Bool) (q : HI.Site L) : ℂ :=
  (window top s t q : ℂ) * symbol b d q

def full (a : ℝ) (b : Bool) (d : Option Bool) (q : HI.Site L) : ℂ :=
  ((1 - lam HY.prof a q : ℝ) : ℂ) * symbol b d q

def four (f : HI.Site L → ℂ) (y : HI.Site L) : ℂ :=
  ((Nn L)⁻¹ : ℂ) * ∑ q, f q * chi q y

def fd {G : Type*} [Add G] (v : G) : ℕ → (G → ℂ) → G → ℂ
  | 0, f => f
  | n+1, f => fun q => fd v n f (q + v) - fd v n f q

def amp (d : Option Bool) (s : ℝ) : ℝ := if d.isSome then 1 else s⁻¹

def deg (d : Option Bool) : ℕ := if d.isSome then 2 else 1

/-- Uniform bounds for differences in either frequency direction. -/
def SmoothBands : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (top : Bool) (s t : ℝ),
    Band top s t → ∀ (b : Bool) (d : Option Bool) (j : Bool) (q : HI.Site L),
    ‖fd (e1 L j) n (piece top s t b d) q‖ ≤ C * amp d s * (2 * Real.pi / L / s)^n

/-- Number of nonzero samples, before taking differences. -/
def CountBands : Prop :=
  ∀ (L : ℕ) [NeZero L] (top : Bool) (s t : ℝ), Band top s t →
    ∀ (b : Bool) (d : Option Bool),
    ((Finset.univ.filter fun q : HI.Site L => piece top s t b d q ≠ 0).card : ℝ) ≤
      32 * s^2 * Nn L

/-- Decay for a single band after summation by parts. -/
def DecayBands : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (top : Bool) (s t : ℝ),
    Band top s t → ∀ (b : Bool) (d : Option Bool) (y : HI.Site L),
    ‖four (piece top s t b d) y‖ ≤ C * s^(deg d) * (1 + s * (1 + dinf y : ℝ))^(-(n:ℤ))

/-- Resummed bound, including the zero-cutoff case. -/
def DecayFull : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (a : ℝ), 0 ≤ a → a ≤ 1 →
    ∀ (b : Bool) (d : Option Bool) (y : HI.Site L),
    let r : ℝ := 1 + dinf y
    ‖four (full a b d) y‖ ≤ C * (r^(deg d))⁻¹ * (1 + a * r)^(-(K:ℤ))

end FH.Q84
