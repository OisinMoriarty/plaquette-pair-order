/-
Scale conversion to the exact volume and time variables of HY.CovItems.
H is the fixed number of layers per unit of physical time. In particular
H = τ⁻¹ when Q.J is the number of rescaled unit cells.
-/
import FH.J86E_Items

open FH.HI MeasureTheory
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} {N n A C D H K δ β τ : ℝ}

/-- At most three shifts per independent density leg. -/
def c5 (H A C D K : ℝ) : ℝ := c20 A C * H * (12 * K + 576 * D)

def c3 (H A C D K : ℝ) : ℝ := c20 A C * H * (3 * K + 6 * D)

theorem c5_nonneg (hH : 0 ≤ H) (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ c5 H A C D K := by unfold c5 c20; positivity

theorem c3_nonneg (hH : 0 ≤ H) (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ c3 H A C D K := by unfold c3 c20; positivity

theorem layers_of_period (hτ : 0 < τ) (hp : β = τ * J) :
    (J : ℝ) ≤ τ⁻¹ * β := by
  rw [hp, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

theorem budget5_le (hn : 0 ≤ n) (hn3 : n ≤ 3) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hJ : (J : ℝ) ≤ H * β) :
    budget5 n (c20 A C * δ * N) D K δ J ≤ c5 H A C D K * δ * (N * β) := by
  have hw : 0 ≤ c20 A C * δ * N := mul_nonneg (mul_nonneg (c20_nonneg hA C) hd) hN
  have hi : 0 ≤ H * β := (Nat.cast_nonneg J).trans hJ
  calc
    _ ≤ 3 * (c20 A C * δ * N) * (4 * K) * (H * β) +
        3^2 * (c20 A C * δ * N) * (64 * D * 1) * (H * β) := by
      unfold budget5
      gcongr
    _ = _ := by unfold c5; ring

theorem budget3_le (hn : 0 ≤ n) (hn3 : n ≤ 3) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hJ : (J : ℝ) ≤ H * β) :
    budget3 n (c20 A C * δ * N) D K δ J ≤ c3 H A C D K * δ * (N * β) := by
  have hw : 0 ≤ c20 A C * δ * N := mul_nonneg (mul_nonneg (c20_nonneg hA C) hd) hN
  have hi : 0 ≤ H * β := (Nat.cast_nonneg J).trans hJ
  calc
    _ ≤ n * (c20 A C * δ * N) * (K + 2 * D * δ) * (H * β) := by
      unfold budget3
      exact mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ 3 * (c20 A C * δ * N) * (K + 2 * D * 1) * (H * β) := by
      gcongr
    _ = _ := by unfold c3; ring

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup V]
    {F : Ω → V}

theorem Estimate.item5_scale
    (h : Estimate P F (budget5 n (c20 A C * δ * Nn L) D K δ J))
    (hn : 0 ≤ n) (hn3 : n ≤ 3) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hJ : (J : ℝ) ≤ H * β) :
    Estimate P F (c5 H A C D K * δ * (Nn L * β)) :=
  h.mono (budget5_le hn hn3 (by unfold Nn; positivity) hA C hD hK hd hd1 hJ)

theorem Estimate.third_scale
    (h : Estimate P F (budget3 n (c20 A C * δ * Nn L) D K δ J))
    (hn : 0 ≤ n) (hn3 : n ≤ 3) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hJ : (J : ℝ) ≤ H * β) :
    Estimate P F (c3 H A C D K * δ * (Nn L * β)) :=
  h.mono (budget3_le hn hn3 (by unfold Nn; positivity) hA C hD hK hd hd1 hJ)

/-- Item 5 has zero-based index 4. The equality is the contribution of
the probed-law expansion, separate from the geometric estimate. -/
theorem Estimate.cov5 {F : Ω → ℝ} {T : Fin 11 → ℝ} {S Cs b : ℝ}
    (h : Estimate P F (b * δ * (Nn L * β)))
    (ht : T 4 = ∫ ω, F ω ∂P) (hb : 0 ≤ b) (hCs : b ≤ Cs)
    (hd : 0 ≤ δ) (hβ : 0 ≤ β) (hS : 0 ≤ S) :
    T 4 ≤ Cs * δ * (Nn L * β + S) := by
  have hN : 0 ≤ Nn L := by unfold Nn; positivity
  have hc := hb.trans hCs
  rw [ht]
  exact (le_abs_self _).trans <| h.abs_integral.trans <|
    mul_le_mul (mul_le_mul_of_nonneg_right hCs hd) (le_add_of_nonneg_right hS)
      (mul_nonneg hN hβ) (mul_nonneg hc hd)

variable [NeZero L] {α γ : Type*} [Countable γ] {Q : HR.Path L}
    {B : Book L Q.J α} {R : Book L Q.J γ} {U : Shifts Q.J} {f : Link L → HI.Site L → ℝ}
    {X : Single L Q.J Q.Ω ℂ}

/-- End-to-end item 5 in HY.CovItems form for complex differentiated
coefficients. The same argument for real coefficients uses item5_all,
Estimate.item5_scale and Estimate.cov5 directly. -/
theorem item5_cov_all (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 3 δ) {Y : γ → Double L Q.J Q.Ω ℂ}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (4 * count Q i k ω) (X k i ω))
    (hn : ∀ a k l i j, AEStronglyMeasurable (Y a k l i j) Q.ℙ)
    (hy : ∀ a k l i j, ∀ᵐ ω ∂Q.ℙ, AACorr R D a B f A U k l i j (Y a k l i j ω))
    (hu : (U.card : ℝ) ≤ 3) (hd1 : δ ≤ 1) (hH : 0 ≤ H) (hJ : (Q.J : ℝ) ≤ H * β)
    (hβ : 0 ≤ β) {T : Fin 11 → ℝ} {S Cs : ℝ} (hS : 0 ≤ S) (hCs : c5 H A C D K ≤ Cs)
    (ht : T 4 = ∫ ω, (item5Value X (fun k l i j ω => ∑' a, Y a k l i j ω) ω).re ∂Q.ℙ) :
    T 4 ≤ Cs * δ * (Nn L * β + S) := by
  have hmain := item5_all d h hD hr (Y := Y) hm hx hn hy
  have he := hmain.item5_scale (Nat.cast_nonneg _) hu d.mass hD h.pos d.small hd1 hJ
  exact he.real_part.cov5 ht (c5_nonneg hH d.mass C hD h.pos) hCs d.small hβ hS

theorem third_h19_all (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 0 δ) {Z : γ → Single L Q.J Q.Ω ℂ}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ, Packet (Sample B f A U k k i i) (count Q i k ω) (X k i ω))
    (hn : ∀ a k i, AEStronglyMeasurable (Z a k i) Q.ℙ)
    (hz : ∀ a k i, ∀ᵐ ω ∂Q.ℙ, LCorr R D a B f A U k i (Z a k i ω))
    (hu : (U.card : ℝ) ≤ 3) (hd1 : δ ≤ 1) (hJ : (Q.J : ℝ) ≤ H * β) :
    |∫ ω, (thirdValue X (fun k i ω => ∑' a, Z a k i ω) ω).re ∂Q.ℙ| ≤
      c3 H A C D K * δ * (Nn L * β) := by
  have hmain := third_all d h hD hr (Z := Z) hm hx hn hz
  have he := hmain.third_scale (Nat.cast_nonneg _) hu d.mass hD h.pos d.small hd1 hJ
  exact he.real_part.abs_integral

end FH.J86.E

#print axioms FH.J86.E.c5_nonneg
#print axioms FH.J86.E.c3_nonneg
#print axioms FH.J86.E.layers_of_period
#print axioms FH.J86.E.budget5_le
#print axioms FH.J86.E.budget3_le
#print axioms FH.J86.E.Estimate.item5_scale
#print axioms FH.J86.E.Estimate.third_scale
#print axioms FH.J86.E.Estimate.cov5
#print axioms FH.J86.E.item5_cov_all
#print axioms FH.J86.E.third_h19_all
