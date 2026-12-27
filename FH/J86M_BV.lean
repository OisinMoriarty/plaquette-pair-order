/-
H.13, items 2–4, 9–10. One density leg, one signed current.
The sample values and the endpoints of the current intervals may differ.
Intervals (s,t] partition any subinterval of a unit cell. Zero-length
intervals, zero samples and a terminal value repeated at the last
sample are all permitted. There is no cardinality or mesh factor.
-/
import FH.Q84M_H18

open MeasureTheory Filter Topology FH.HI FH.HR
noncomputable section
namespace FH.J86M

/-- The same interval bound as in HR.Path.SupL2, at one history. -/
def Bounds (G : ℝ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |G s t| ≤ b

/-- Signed increments described by a primitive. -/
def Increments (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ s t u, G s t + G t u = G s u

theorem Bounds.nonneg {G : ℝ → ℝ → ℝ} {b : ℝ} (h : Bounds G b) : 0 ≤ b :=
  (abs_nonneg _).trans (h 0 0 le_rfl le_rfl zero_le_one)

/-- Only a finite initial segment of the time sequence is ever inspected. -/
structure Grid where
  n : ℕ
  t : ℕ → ℝ
  mono : MonotoneOn t (Set.Iic n)
  mem : ∀ i ≤ n, t i ∈ Set.Icc (0 : ℝ) 1

/-- A variation bound in its defining form, valid for every finite ordered sample. -/
def VariationLe (φ : ℝ → ℂ) (V : ℝ) : Prop :=
  ∀ p : Grid, (∑ j ∈ Finset.range p.n, ‖φ (p.t (j+1)) - φ (p.t j)‖) ≤ V

/-- The charge for a sampled density. The final increment may be made
zero by repeating the last value. -/
def cost (n : ℕ) (v : ℕ → ℂ) : ℝ :=
  ‖v 0‖ + ∑ j ∈ Finset.range n, ‖v (j+1) - v j‖

theorem cost_nonneg (n : ℕ) (v : ℕ → ℂ) : 0 ≤ cost n v :=
  add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem cost_le {φ : ℝ → ℂ} {M V : ℝ} (p : Grid)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t‖ ≤ M) (hV : VariationLe φ V) :
    cost p.n (φ ∘ p.t) ≤ M + V :=
  add_le_add (hM _ (p.mem 0 (Nat.zero_le _))) (hV p)

namespace Grid

/-- Test a signed increment on the constant pieces of a density. -/
def pair (p : Grid) (v : ℕ → ℂ) (G : ℝ → ℝ → ℝ) : ℂ :=
  ∑ j ∈ Finset.range p.n, v j * (G (p.t j) (p.t (j+1)) : ℂ)

/-- Discrete integration by parts using interval tails. -/
theorem parts (p : Grid) (v : ℕ → ℂ) {G : ℝ → ℝ → ℝ} (hG : Increments G) :
    p.pair v G = v 0 * (G (p.t 0) (p.t p.n) : ℂ) +
      ∑ j ∈ Finset.range p.n, (v (j+1) - v j) * (G (p.t (j+1)) (p.t p.n) : ℂ) := by
  let u : ℕ → ℂ := fun j => (G (p.t j) (p.t p.n) : ℂ)
  have hz : u p.n = 0 := by
    have h := hG (p.t p.n) (p.t p.n) (p.t p.n)
    have : G (p.t p.n) (p.t p.n) = 0 := by linarith
    simp [u, this]
  have hdiff (j : ℕ) : (G (p.t j) (p.t (j+1)) : ℂ) = u j - u (j+1) := by
    unfold u
    rw [← Complex.ofReal_sub, ← eq_sub_iff_add_eq.mpr (hG (p.t j) (p.t (j+1)) (p.t p.n))]
  calc
    _ = ∑ j ∈ Finset.range p.n, ((v (j+1) - v j) * u (j+1) -
          (v (j+1) * u (j+1) - v j * u j)) := by
      exact Finset.sum_congr rfl fun j _ => by rw [hdiff]; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => v j * u j), hz]
      change _ = v 0 * u 0 + ∑ j ∈ Finset.range p.n, (v (j+1) - v j) * u (j+1)
      ring

theorem norm_pair (p : Grid) (v : ℕ → ℂ) {G : ℝ → ℝ → ℝ} {b : ℝ}
    (hG : Increments G) (hb : Bounds G b) :
    ‖p.pair v G‖ ≤ cost p.n v * b := by
  have tail (j : ℕ) (hj : j ≤ p.n) : ‖(G (p.t j) (p.t p.n) : ℂ)‖ ≤ b := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb _ _ (p.mem j hj).1 (p.mono (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr le_rfl) hj) (p.mem _ le_rfl).2
  rw [p.parts v hG, cost, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (tail 0 (Nat.zero_le _)) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (tail (j+1) (Finset.mem_range.mp hj)) (norm_nonneg _)

/-- Genuine bounded variation samples, with separate density sampling
grid q and current endpoints p. This allows left, right and tagged samples. -/
theorem norm_pair_bv (p q : Grid) (he : p.n = q.n)
    {φ : ℝ → ℂ} {G : ℝ → ℝ → ℝ} {M V b : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t‖ ≤ M) (hV : VariationLe φ V)
    (hG : Increments G) (hb : Bounds G b) :
    ‖p.pair (φ ∘ q.t) G‖ ≤ (M + V) * b := by
  refine (p.norm_pair _ hG hb).trans (mul_le_mul_of_nonneg_right ?_ hb.nonneg)
  rw [he]
  exact cost_le q hM hV

end Grid

section Current
variable {L : ℕ} [NeZero L] (Q : HR.Path L) (w : Link L → ℝ) (k : Fin Q.J)

/-- The actual signed current on one cell with oriented link weights. -/
def current (ω : Q.Ω) (s t : ℝ) : ℝ := Q.X Q.A w k.val s t ω

theorem current_inc (ω : Q.Ω) : Increments (current Q w k ω) := by
  intro s t u
  unfold current HR.Path.X HR.Path.inc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- One simultaneous event controls all grids, sample values, and their
path-dependent choices, using the same measurable square as SupL2. -/
theorem current_samples {b : ℝ}
    (h : Q.SupL2 (fun s t ω => Q.X Q.A w k.val s t ω) b) :
    ∃ g : Q.Ω → ℝ, Integrable (fun ω => g ω ^ 2) Q.ℙ ∧
      (∀ᵐ ω ∂Q.ℙ, ∀ (p : Grid) (v : ℕ → ℂ),
        ‖p.pair v (current Q w k ω)‖ ≤ cost p.n v * g ω) ∧
      0 ≤ b ∧ ∫ ω, g ω ^ 2 ∂Q.ℙ ≤ b ^ 2 := by
  obtain ⟨g, hi, hm, hb, he⟩ := h
  refine ⟨g, hi, ?_, hb, he⟩
  filter_upwards [hm] with ω hω
  exact fun p v => p.norm_pair v (current_inc Q w k ω) hω

end Current

end FH.J86M
#print axioms FH.J86M.Bounds.nonneg
#print axioms FH.J86M.cost_nonneg
#print axioms FH.J86M.cost_le
#print axioms FH.J86M.Grid.parts
#print axioms FH.J86M.Grid.norm_pair
#print axioms FH.J86M.Grid.norm_pair_bv
#print axioms FH.J86M.current_inc
#print axioms FH.J86M.current_samples
