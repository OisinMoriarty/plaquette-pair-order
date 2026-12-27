/-
H.10.  Partitions may contain repeated endpoints.  To use H.9 at the common
mesh, enlarge the tested interval inside the cell.  No monotonicity assertion
about varpi, whose cutoff moves, is needed.
-/
import FH.D84G_Base

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

variable {n : ℕ} {τ : ℕ → ℝ} {δ : ℝ}

theorem part_mono (p : Path.Part n τ δ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (p.mono j (by omega))

theorem part_in (p : Path.Part n τ δ) {m : ℕ} (hm : m < n) :
    0 ≤ τ m ∧ τ m ≤ τ (m+1) ∧ τ (m+1) ≤ 1 :=
  ⟨p.z.symm.le.trans (part_mono p (Nat.zero_le _) hm.le), p.mono m hm,
    (part_mono p (show m+1 ≤ n from hm) le_rfl).trans_eq p.o⟩

theorem widths (p : Path.Part n τ δ) :
    ∑ m ∈ Finset.range n, (τ (m+1) - τ m) = 1 := by
  rw [Finset.sum_range_sub τ n, p.z, p.o, sub_zero]

theorem mesh_pos (p : Path.Part n τ δ) : 0 < δ := by
  by_contra! h
  have hsum := Finset.sum_nonpos (s := Finset.range n)
    (f := fun m => τ (m+1) - τ m) fun m hm =>
      (p.mesh m (Finset.mem_range.mp hm)).trans h
  rw [widths p] at hsum
  exact one_pos.not_ge hsum

theorem widths_sq (p : Path.Part n τ δ) :
    ∑ m ∈ Finset.range n, (τ (m+1) - τ m) ^ 2 ≤ δ := by
  calc
    _ ≤ ∑ m ∈ Finset.range n, δ * (τ (m+1) - τ m) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (p.mesh m (Finset.mem_range.mp hm))
        (sub_nonneg.mpr (p.mono m (Finset.mem_range.mp hm)))
    _ = δ := by rw [← Finset.mul_sum, widths p, mul_one]

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ}
variable {Cs cs νt δ₀ R₀ : ℝ}

omit [NeZero L] in
theorem pad (hQ : Q.Wf) (h : D84G.Modulus Q k Cs cs νt δ₀ R₀)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (i : Link L) (ω : Q.Ω)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hw : t-s ≤ δ) :
    Q.inc Q.Dl i k s t ω ≤ varpi Cs cs νt δ₀ R₀ δ := by
  let a := min s (1-δ)
  have ha : 0 ≤ a := le_min hs (by linarith)
  have has : a ≤ s := min_le_left _ _
  have ha1 : a + δ ≤ 1 := by linarith [show a ≤ 1-δ from min_le_right _ _]
  have hta : t ≤ a + δ := by
    have h' : t-δ ≤ a := le_min (by linarith) (by linarith)
    linarith
  have h1 := (hQ.mono i k ω a s ha has (hst.trans ht)).2
  have h2 := (hQ.mono i k ω t (a+δ) (hs.trans hst) hta ha1).2
  have h3 := h i ω a (a+δ) ha (by linarith) ha1 (by linarith)
  rw [add_sub_cancel_left] at h3
  unfold Path.inc at *
  linarith

omit [NeZero L] in
theorem value_nonneg (hQ : Q.Wf) (h : D84G.Modulus Q k Cs cs νt δ₀ R₀)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) : 0 ≤ varpi Cs cs νt δ₀ R₀ δ := by
  letI := hQ.prob
  obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (NeZero.ne (Q.ℙ Set.univ))
  let i : Link L := (0, false)
  have hi := h i ω 0 δ le_rfl hd (by linarith) (by linarith)
  rw [sub_zero] at hi
  exact (hQ.mono i k ω 0 δ le_rfl hd.le (by linarith)).2.trans hi

theorem sum_X_part (p : Path.Part n τ δ)
    (Q : Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (w : Link L → ℝ) (k : ℕ) (ω : Q.Ω) :
    ∑ m ∈ Finset.range n, Q.X F w k (τ m) (τ (m+1)) ω = Q.X F w k 0 1 ω := by
  unfold Path.X Path.inc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => F i k (τ j) ω) n, p.z, p.o]

/-- A first derivative correction controlled by the variation on each piece.
The common multiplier M can be any upper bound for the full-cell variations. -/
theorem correction_sq (hQ : Q.Wf) (h : D84G.Modulus Q k Cs cs νt δ₀ R₀)
    (p : Path.Part n τ δ) (hd : δ ≤ 1/2) (w : Link L → ℝ)
    (ω : Q.Ω) {M : ℝ} (hM : ∀ i, Q.inc Q.Dl i k 0 1 ω ≤ M)
    (d : ℕ → ℝ)
    (hdv : ∀ m < n, |d m| ≤ Q.X Q.Dl (fun i => |w i|) k (τ m) (τ (m+1)) ω) :
    ∑ m ∈ Finset.range n, d m ^ 2 ≤ M * varpi Cs cs νt δ₀ R₀ δ * (∑ i, |w i|)^2 := by
  let v := varpi Cs cs νt δ₀ R₀ δ
  have hv : 0 ≤ v := value_nonneg hQ h (mesh_pos p) hd
  let a : ℕ → ℝ := fun m => Q.X Q.Dl (fun i => |w i|) k (τ m) (τ (m+1)) ω
  have hi : ∀ m < n, a m ≤ v * ∑ i, |w i| := by
    intro m hm
    obtain ⟨h0,h1,h2⟩ := part_in p hm
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pad hQ h (mesh_pos p) hd i ω h0 h1 h2 (p.mesh m hm)) (abs_nonneg _)
  have hs : ∑ m ∈ Finset.range n, a m ≤ M * ∑ i, |w i| := by
    unfold a
    rw [sum_X_part p, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
  calc
    _ ≤ ∑ m ∈ Finset.range n, a m * (v * ∑ i, |w i|) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      have left : |d m| ≤ a m := hdv m hm'
      rw [← sq_abs, pow_two]
      exact mul_le_mul left (left.trans (hi m hm')) (abs_nonneg _) ((abs_nonneg _).trans left)
    _ ≤ (M * ∑ i, |w i|) * (v * ∑ i, |w i|) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by unfold v; ring

#print axioms part_mono
#print axioms part_in
#print axioms widths
#print axioms mesh_pos
#print axioms widths_sq
#print axioms pad
#print axioms value_nonneg
#print axioms sum_X_part
#print axioms correction_sq

end FH.HR.D84P
