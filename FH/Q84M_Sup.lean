/-
H18: finite triangle inequalities for HR.Path.SupL2.  Every use of the
majorant is simultaneous in the two times.  Only its square must be
integrable, so we can combine majorants by weighted sums of their squares.
-/
import FH.HR_Path

open MeasureTheory Filter FH.HI FH.HR
noncomputable section
namespace FH.Q84M

variable {L : ℕ} {Q : HR.Path L}
variable {G H : ℝ → ℝ → Q.Ω → ℝ} {b c : ℝ}

theorem sup_mono (h : Q.SupL2 G b) (hbc : b ≤ c) : Q.SupL2 G c := by
  obtain ⟨g, hi, hg, hb, he⟩ := h
  exact ⟨g, hi, hg, hb.trans hbc, he.trans (pow_le_pow_left₀ hb hbc 2)⟩

theorem sup_le (h : Q.SupL2 G b)
    (hHG : ∀ᵐ ω ∂Q.ℙ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |H s t ω| ≤ |G s t ω|) :
    Q.SupL2 H b := by
  obtain ⟨g, hi, hg, hb, he⟩ := h
  refine ⟨g, hi, ?_, hb, he⟩
  filter_upwards [hHG, hg] with ω hω gω
  exact fun s t hs hst ht => (hω s t hs hst ht).trans (gω s t hs hst ht)

theorem sup_zero : Q.SupL2 (fun _ _ _ => 0) 0 := by
  refine ⟨fun _ => 0, ?_, ?_, le_rfl, ?_⟩
  · simp
  · simp
  · simp

theorem sup_neg (h : Q.SupL2 G b) : Q.SupL2 (fun s t ω => -G s t ω) b :=
  sup_le h <| Eventually.of_forall fun _ _ _ _ _ _ => (abs_neg _).le

private theorem vanish {g : Q.Ω → ℝ}
    (hi : Integrable (fun ω => g ω ^ 2) Q.ℙ)
    (he : ∫ ω, g ω ^ 2 ∂Q.ℙ ≤ b ^ 2) :
    ∀ᵐ ω ∂Q.ℙ, b = 0 → g ω = 0 := by
  by_cases hb : b = 0
  · subst b
    have h0 : (∫ ω, g ω ^ 2 ∂Q.ℙ) = 0 :=
      le_antisymm (by simpa using he) (integral_nonneg fun _ => sq_nonneg _)
    have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h0
    filter_upwards [h] with ω hω
    change g ω ^ 2 = 0 at hω
    exact fun _ => sq_eq_zero_iff.mp hω
  · exact Eventually.of_forall fun _ h => False.elim (hb h)

private theorem weighted_sq (hb : 0 ≤ b) (hc : 0 ≤ c) {x y : ℝ}
    (hx : b = 0 → x = 0) (hy : c = 0 → y = 0) :
    (x + y)^2 ≤ (b+c)/b * x^2 + (b+c)/c * y^2 := by
  rcases hb.eq_or_lt with hb | hb
  · rw [← hb, hx hb.symm]
    by_cases h : c = 0
    · simp [h, hy h]
    · simp [h]
  rcases hc.eq_or_lt with hc | hc
  · simp [← hc, hy hc.symm, hb.ne']
  field_simp
  nlinarith [sq_nonneg (c*x - b*y)]

private theorem weighted_budget (b c : ℝ) : (b+c)/b * b^2 = (b+c)*b := by
  rw [pow_two, ← mul_assoc]
  by_cases h : b = 0
  · simp [h]
  · rw [div_mul_cancel₀ _ h]

/-- Minkowski for the outer L² bound, including zero budgets. -/
theorem sup_add (hG : Q.SupL2 G b) (hH : Q.SupL2 H c) :
    Q.SupL2 (fun s t ω => G s t ω + H s t ω) (b + c) := by
  obtain ⟨g, gi, hg, hb, ge⟩ := hG
  obtain ⟨h, hi, hh, hc, he⟩ := hH
  let Z : Q.Ω → ℝ := fun ω => (b+c)/b * g ω^2 + (b+c)/c * h ω^2
  have Z0 : ∀ ω, 0 ≤ Z ω := fun ω => by unfold Z; positivity
  have Zeq : (fun ω => (Real.sqrt (Z ω))^2) = Z := funext fun ω => Real.sq_sqrt (Z0 ω)
  refine ⟨fun ω => Real.sqrt (Z ω), ?_, ?_, add_nonneg hb hc, ?_⟩
  · rw [Zeq]
    exact (gi.const_mul _).add (hi.const_mul _)
  · filter_upwards [hg, hh, vanish gi ge, vanish hi he] with ω gω hω gz hz
    intro s t hs hst ht
    exact (abs_add_le _ _).trans <| (add_le_add (gω s t hs hst ht) (hω s t hs hst ht)).trans <|
      Real.le_sqrt_of_sq_le (weighted_sq hb hc gz hz)
  · rw [show (∫ ω, (Real.sqrt (Z ω))^2 ∂Q.ℙ) = ∫ ω, Z ω ∂Q.ℙ from congrArg (fun f => ∫ ω, f ω ∂Q.ℙ) Zeq]
    unfold Z
    rw [integral_add (gi.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ge (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
    rw [weighted_budget, add_comm b c, weighted_budget]
    exact le_of_eq (by ring)

section Weights
variable [NeZero L] {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {k : ℕ}
variable {w v : Link L → ℝ}

/-- The same outer norm bound, specialized to the increment with weights w. -/
def XBound (Q : HR.Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (k : ℕ)
    (w : Link L → ℝ) (b : ℝ) : Prop :=
  Q.SupL2 (fun s t ω => Q.X F w k s t ω) b

theorem XBound.mono (h : XBound Q F k w b) (hbc : b ≤ c) : XBound Q F k w c :=
  sup_mono h hbc

theorem XBound.zero : XBound Q F k (fun _ => 0) 0 := by
  simpa [XBound, HR.Path.X] using (sup_zero (Q := Q))

theorem XBound.neg (h : XBound Q F k w b) : XBound Q F k (fun i => -w i) b := by
  unfold XBound at *
  simpa only [HR.Path.X, neg_mul, Finset.sum_neg_distrib] using sup_neg h

theorem XBound.add (h : XBound Q F k w b) (h' : XBound Q F k v c) :
    XBound Q F k (fun i => w i + v i) (b + c) := by
  unfold XBound at *
  simpa only [HR.Path.X, add_mul, Finset.sum_add_distrib] using sup_add h h'

theorem XBound.sum {ι : Type*} (S : Finset ι) (f : ι → Link L → ℝ) (a : ι → ℝ)
    (h : ∀ j ∈ S, XBound Q F k (f j) (a j)) :
    XBound Q F k (fun i => ∑ j ∈ S, f j i) (∑ j ∈ S, a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (XBound.zero (Q := Q) (F := F) (k := k))
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Weights
end FH.Q84M

#print axioms FH.Q84M.sup_add
#print axioms FH.Q84M.XBound.sum
