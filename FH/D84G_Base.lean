import FH.HR_Path

/-! H.10 at a single cell. All constants and all path hypotheses stay local. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] (Q : Path L)

/-- H.9 at the point and cell in question, for strictly positive lengths. -/
def Modulus (k : ℕ) (Cs cs νt δ₀ R₀ : ℝ) : Prop :=
  ∀ i ω s t, 0 ≤ s → s < t → t ≤ 1 → t - s ≤ 1/2 →
    Q.inc Q.Dl i k s t ω ≤ varpi Cs cs νt δ₀ R₀ (t - s)

/-- H.10(a). -/
def Mean (k : ℕ) (C : ℝ) : Prop :=
  ∀ i, ∫ ω, Q.inc Q.K i k 0 1 ω ∂Q.ℙ ≤ C

/-- H.10(b), including possibly repeated endpoints. -/
def Counts (k : ℕ) (C η Cs cs νt δ₀ R₀ : ℝ) : Prop :=
  ∀ (w : Link L → ℝ) (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ),
    (∀ i, 0 ≤ w i) → δ ≤ 1/2 → Path.Part n τ δ →
    ∑ m ∈ Finset.range n, ∫ ω, (Q.X Q.K w k (τ m) (τ (m+1)) ω)^2 ∂Q.ℙ ≤
      C * ∑ i, w i ^ 2 + C * (δ + varpi Cs cs νt δ₀ R₀ δ + η) * (∑ i, |w i|)^2

/-- H.10(c) for the chosen field, without any mesh restriction. -/
def Signed (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (k : ℕ) (C η : ℝ) : Prop :=
  ∀ (w : Link L → ℝ) (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ), Path.Part n τ δ →
    ∑ m ∈ Finset.range n, ∫ ω, (Q.X F w k (τ m) (τ (m+1)) ω)^2 ∂Q.ℙ ≤
      C * ∑ i, w i ^ 2 + C * η * (∑ i, |w i|)^2

/-- Endpoints at depth d. The increments of Path are over (s,t]. -/
def tick (d i : ℕ) : ℝ := (i : ℝ) / (2 : ℝ)^d

theorem tick_nonneg (d i : ℕ) : 0 ≤ tick d i := by unfold tick; positivity

theorem tick_mono (d : ℕ) : Monotone (tick d) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem tick_zero (d : ℕ) : tick d 0 = 0 := by simp [tick]

theorem tick_last (d : ℕ) : tick d (2^d) = 1 := by simp [tick]

theorem tick_le_one {d i : ℕ} (hi : i ≤ 2^d) : tick d i ≤ 1 :=
  (tick_mono d hi).trans_eq (tick_last d)

theorem tick_step (d i : ℕ) : tick d (i+1) - tick d i = ((2:ℝ)^d)⁻¹ := by
  simp only [tick, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left, one_div]

theorem tick_part (d : ℕ) : Path.Part (2^d) (tick d) ((2:ℝ)^d)⁻¹ :=
  ⟨tick_zero d, tick_last d, fun m _ => tick_mono d (Nat.le_succ m),
    fun m _ => (tick_step d m).le⟩

#print axioms tick_nonneg
#print axioms tick_mono
#print axioms tick_zero
#print axioms tick_last
#print axioms tick_le_one
#print axioms tick_step
#print axioms tick_part

end FH.HR.D84G
