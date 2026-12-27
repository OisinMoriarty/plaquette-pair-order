/-
H.4 at a microscopic entry. One real flow, one linear z insertion. The
factor i is removed exactly once in the first-variation identity. Spatial
and time bins may be grouped without increasing the mass bound.
-/
import FH.C86F_Visits

open Matrix FH.HI FH.P FH.PA
noncomputable section
namespace FH.C86F

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K]

def pairing (z j : E → ℝ) := ∑ e, z e * j e

lemma pairing_neg (z j : E → ℝ) : pairing z (-j) = -pairing z j := by
  simp [pairing, Finset.sum_neg_distrib]

lemma pairing_abs (z j : E → ℝ) {R : ℝ} (h : ∀ e, |z e| ≤ R) :
    |pairing z j| ≤ R * ∑ e, |j e| := by
  unfold pairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h e) (abs_nonneg _)

/-- Push a single event to arbitrary finite probe labels. A label may
include its bond and the time bin in which this event occurs. -/
def sampled (bin : E → K) (j : E → ℝ) (k : K) :=
  ∑ e, if bin e = k then j e else 0

lemma sampled_pairing (bin : E → K) (z : K → ℝ) (j : E → ℝ) :
    pairing z (sampled bin j) = pairing (fun e => z (bin e)) j := by
  simp only [pairing, sampled, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

lemma sampled_mass (bin : E → K) (j : E → ℝ) :
    ∑ k, |sampled bin j k| ≤ ∑ e, |j e| := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    Finset.abs_sum_le_sum_abs (fun e => if bin e = k then j e else 0) Finset.univ)).trans ?_
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun e _ => by
    rw [Finset.sum_eq_single (bin e)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim)

/-- Along the real probe row z, with complex scale t. -/
def line (w : ℂ) (j z : E → ℝ) (t : ℂ) :=
  w * (1 + t * (Complex.I * (pairing z j : ℂ)))

def probe (w : ℂ) (j z : E → ℝ) := line w j z 1

lemma probe_zero (w : ℂ) (j : E → ℝ) : probe w j 0 = w := by
  simp [probe, line, pairing]

lemma probe_vanish (j z : E → ℝ) : probe 0 j z = 0 := zero_mul _

lemma probe_star (w : ℂ) (j z : E → ℝ) : probe (star w) (-j) z = star (probe w j z) := by
  simp [probe, line, pairing_neg]

lemma line_derivative (w : ℂ) (j z : E → ℝ) (t : ℂ) :
    HasDerivAt (line w j z) (w * (Complex.I * (pairing z j : ℂ))) t := by
  simpa only [id_eq, one_mul, line] using
    (((hasDerivAt_id t).mul_const (Complex.I * (pairing z j : ℂ))).const_add 1).const_mul w

/-- This also applies when w vanishes. -/
theorem signed_response (w : ℂ) (j z : E → ℝ) :
    -Complex.I * deriv (line w j z) 0 = w * (pairing z j : ℂ) := by
  rw [(line_derivative w j z 0).deriv]
  linear_combination -w * (pairing z j : ℂ) * Complex.I_sq


variable {D : Local} {s : FHG.Shape} {b : SBas D} {l : Lt s} {e : Bd s}
  {β α : s.V → b.Λ} {ε : ℝ} {hor : Bool}

def grad (g : s.V → ℝ) (e : Bd s) := g (bsn e) - g (bfs e)

def chargeRow (b : SBas D) (β α : s.V → b.Λ) (g : s.V → ℝ) :=
  ∑ x, g x * (b.q (β x) - b.q (α x))

theorem marked_response (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool)
    (l : Lt s) (β α : s.V → b.Λ) (g : s.V → ℝ) :
    -Complex.I * deriv (line (weight₀ b ε hor l β α) (current b l β α) (grad g)) 0 =
      weight₀ b ε hor l β α * (chargeRow b β α g : ℂ) := by
  rw [signed_response]
  by_cases hn : weight₀ b ε hor l β α = 0
  · rw [hn, zero_mul, zero_mul]
  · rw [show pairing (grad g) (current b l β α) = chargeRow b β α g from
      (weight₀_row hD hn g).symm]

theorem ordinary_response (hD : D.Good) (b : SBas D) (ne : bfs e ≠ bsn e)
    (β α : s.V → b.Λ) (g : s.V → ℝ) :
    -Complex.I * deriv (line (ordinary b e β α) (ordinaryCurrent b e β α) (grad g)) 0 =
      ordinary b e β α * (chargeRow b β α g : ℂ) := by
  rw [signed_response]
  by_cases hn : ordinary b e β α = 0
  · rw [hn, zero_mul, zero_mul]
  · rw [show pairing (grad g) (ordinaryCurrent b e β α) = chargeRow b β α g from
      (ordinary_row hD ne hn g).symm]

theorem marked_bin_mass (hD : D.Good) (hn : weight₀ b ε hor l β α ≠ 0) (bin : Bd s → K) :
    ∑ k, |sampled bin (current b l β α) k| ≤ (l.deg : ℝ) / 2 := by
  obtain ⟨hs, -, hm⟩ := (weight₀_ne hD).mp hn
  exact (sampled_mass bin _).trans (current_half_mass hD hs hm)

theorem ordinary_bin_mass (hD : D.Good) (ne : bfs e ≠ bsn e)
    (hn : ordinary b e β α ≠ 0) (bin : Bd s → K) :
    ∑ k, |sampled bin (ordinaryCurrent b e β α) k| ≤ 1 :=
  (sampled_mass bin _).trans_eq (ordinary_mass hD ne hn)

end FH.C86F

#print axioms FH.C86F.pairing_neg
#print axioms FH.C86F.pairing_abs
#print axioms FH.C86F.sampled_pairing
#print axioms FH.C86F.sampled_mass
#print axioms FH.C86F.probe_zero
#print axioms FH.C86F.probe_vanish
#print axioms FH.C86F.probe_star
#print axioms FH.C86F.line_derivative
#print axioms FH.C86F.signed_response
#print axioms FH.C86F.marked_response
#print axioms FH.C86F.ordinary_response
#print axioms FH.C86F.marked_bin_mass
#print axioms FH.C86F.ordinary_bin_mass
