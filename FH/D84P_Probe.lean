/-
H.10(a–c).  Local inputs at one cell.  Real components suffice.
The full model would supply these identities by differentiating the probed
partition function.  Neither Path nor its Wf predicate contains such data.
-/
import FH.D84P_Block
import FH.D84P_Part

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

variable {L : ℕ} [NeZero L]

/-- The signed tests are kept distinct even if the primitives coincide. -/
def field (Q : Path L) (b : Bool) := if b then Q.A else Q.C

/-- Exact first l response, second l response and second a / z responses.
Times are local coordinates of the fixed unit cell. -/
structure Responses (L : ℕ) where
  one : Link L → ℝ
  count : (Link L → ℝ) → ℝ → ℝ → ℝ
  signed : Bool → (Link L → ℝ) → ℝ → ℝ → ℝ

/-- Finite trace estimates used on the exact side. -/
structure ExactBounds (E : Responses L) (M : ℝ) : Prop where
  one : ∀ i, E.one i ≤ M
  count : ∀ w s t, 0 ≤ s → s ≤ t → t ≤ 1 → t-s ≤ 1/2 →
    E.count w s t ≤ M * (t-s)^2 * (∑ i, |w i|)^2
  signed : ∀ b w s t, 0 ≤ s → s ≤ t → t ≤ 1 → 0 ≤ E.signed b w s t

/-- First derivative of a single rate on the unit cell. -/
def FirstJet (Q : Path L) (k : ℕ) (M η : ℝ) (i : Link L) (e : ℝ) : Prop :=
  ∃ (d : Q.Ω → ℝ) (r : ℝ),
    (∀ᵐ ω ∂Q.ℙ, |d ω| ≤ Q.inc Q.Dl i k 0 1 ω) ∧ |r| ≤ M * η ∧
    Integrable (fun ω => Q.inc Q.K i k 0 1 ω + d ω) Q.ℙ ∧
    e = (∫ ω, Q.inc Q.K i k 0 1 ω + d ω ∂Q.ℙ) + r

/-- Second derivative identity on the disjoint union of diagonal time
rectangles.  U gives the square and the same-event term with their signs.
The Hessian correction c and the residual r are tested on each rectangle.
Only the sum of the effective jets needs to be integrable. -/
def SecondJet (Q : Path L) (M η δ₀ : ℝ) (n : ℕ) (w : Link L → ℝ)
    (e : ℕ → ℝ) (U : ℕ → Q.Ω → ℝ) : Prop :=
  ∃ (c : Q.Ω → ℕ → Link L → Link L → ℝ) (r : ℕ → Link L → Link L → ℝ),
    (∀ᵐ ω ∂Q.ℙ, CrossTV n (c ω) (M * δ₀)) ∧ PairTV n r (M * η) ∧
    Integrable (fun ω => ∑ m ∈ Finset.range n, (U m ω + quad w (c ω m))) Q.ℙ ∧
    ∑ m ∈ Finset.range n, e m =
      (∫ ω, ∑ m ∈ Finset.range n, (U m ω + quad w (c ω m)) ∂Q.ℙ) +
        ∑ m ∈ Finset.range n, quad w (r m)

/-- Primitive probe identities and variation bounds on the positive law at
one cell.  For l, d is the first correction.  For a/z, j is the sum of
squared marks at bare events on bond i.  It costs at most four per event. -/
structure Identities (Q : Path L) (k : ℕ) (M η δ₀ : ℝ) (E : Responses L) : Prop where
  full : ∀ᵐ ω ∂Q.ℙ, ∀ i, Q.inc Q.Dl i k 0 1 ω ≤ M * δ₀
  first : ∀ i, FirstJet Q k M η i (E.one i)
  count : ∀ (w : Link L → ℝ) (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ),
    (∀ i, 0 ≤ w i) → δ ≤ 1/2 → Path.Part n τ δ →
    ∃ d : ℕ → Q.Ω → ℝ,
      (∀ᵐ ω ∂Q.ℙ, ∀ m < n,
        |d m ω| ≤ Q.X Q.Dl (fun i => |w i|) k (τ m) (τ (m+1)) ω) ∧
      SecondJet Q M η δ₀ n w (fun m => E.count w (τ m) (τ (m+1)))
        (fun m ω => (Q.X Q.K w k (τ m) (τ (m+1)) ω + d m ω)^2 -
          Q.X Q.K (fun i => w i ^ 2) k (τ m) (τ (m+1)) ω)
  signed : ∀ (b : Bool) (w : Link L → ℝ) (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ),
    Path.Part n τ δ →
    ∃ j : ℕ → Link L → Q.Ω → ℝ,
      (∀ᵐ ω ∂Q.ℙ, ∀ m < n, ∀ i, j m i ω ≤ 4 * Q.inc Q.K i k (τ m) (τ (m+1)) ω) ∧
      SecondJet Q M η δ₀ n w (fun m => E.signed b w (τ m) (τ (m+1)))
        (fun m ω => -(Q.X (field Q b) w k (τ m) (τ (m+1)) ω)^2 +
          ∑ i, w i ^ 2 * j m i ω)

/-- H.6–H.7 derivative inputs plus exact heat trace control. M is chosen
independently of the time modulus and of the point. -/
def Probes (Q : Path L) (k : ℕ) (M η δ₀ : ℝ) : Prop :=
  ∃ E : Responses L, Identities Q k M η δ₀ E ∧ ExactBounds E M

variable {Q : Path L} {M η δ₀ : ℝ} {n : ℕ} {w : Link L → ℝ}
variable {e : ℕ → ℝ} {U : ℕ → Q.Ω → ℝ}

/-- The union identity follows directly from the individual second
derivative identities, with no interval-count penalty. -/
theorem SecondJet.of_each (c : Q.Ω → ℕ → Link L → Link L → ℝ)
    (r : ℕ → Link L → Link L → ℝ)
    (hc : ∀ᵐ ω ∂Q.ℙ, CrossTV n (c ω) (M * δ₀)) (hr : PairTV n r (M * η))
    (hi : ∀ m < n, Integrable (fun ω => U m ω + quad w (c ω m)) Q.ℙ)
    (he : ∀ m < n, e m = (∫ ω, U m ω + quad w (c ω m) ∂Q.ℙ) + quad w (r m)) :
    SecondJet Q M η δ₀ n w e U := by
  have h := fun m (hm : m ∈ Finset.range n) => hi m (Finset.mem_range.mp hm)
  refine ⟨c, r, hc, hr, integrable_finset_sum _ h, ?_⟩
  rw [integral_finset_sum _ h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm => he m (Finset.mem_range.mp hm)

/-- Separate the two variation budgets while retaining genuine integrability
of the effective probe. -/
theorem SecondJet.project (j : SecondJet Q M η δ₀ n w e U) :
    ∃ Y : Q.Ω → ℝ, Integrable Y Q.ℙ ∧
      (∀ᵐ ω ∂Q.ℙ, |Y ω - ∑ m ∈ Finset.range n, U m ω| ≤ M * δ₀ * ∑ i, w i ^ 2) ∧
      |(∑ m ∈ Finset.range n, e m) - ∫ ω, Y ω ∂Q.ℙ| ≤ M * η * (∑ i, |w i|)^2 := by
  obtain ⟨c, r, hc, hr, hi, he⟩ := j
  refine ⟨_, hi, ?_, ?_⟩
  · filter_upwards [hc] with ω hω
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact hω.contract w
  · rw [he, add_sub_cancel_left]
    exact hr.contract w

#print axioms SecondJet.of_each
#print axioms SecondJet.project

end FH.HR.D84P
