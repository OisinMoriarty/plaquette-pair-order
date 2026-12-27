/-
Scale conversion to the exact volume and time variables of HY.CovItems.
H is the fixed number of layers per unit of physical time. In particular
H = τ⁻¹ when Q.J is the number of rescaled unit cells.
-/
import FH.J86E_Constants

open FH.HI MeasureTheory
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} {N n v A C D H K δ β : ℝ}

/-- A fixed upper bound v on shifts per independent density leg. -/
def c5v (v H A C D K : ℝ) : ℝ := c20 A C * H * (v * (4 * K) + v^2 * (64 * D))

def c3v (v H A C D K : ℝ) : ℝ := c20 A C * H * (v * (K + 2 * D))

theorem c5v_nonneg (hv : 0 ≤ v) (hH : 0 ≤ H) (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ c5v v H A C D K := by unfold c5v c20; positivity

theorem c3v_nonneg (hv : 0 ≤ v) (hH : 0 ≤ H) (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ c3v v H A C D K := by unfold c3v c20; positivity

theorem budget5_le_v (hn : 0 ≤ n) (hnV : n ≤ v) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hJ : (J : ℝ) ≤ H * β) :
    budget5 n (c20 A C * δ * N) D K δ J ≤ c5v v H A C D K * δ * (N * β) := by
  have hv := hn.trans hnV
  have hw : 0 ≤ c20 A C * δ * N := mul_nonneg (mul_nonneg (c20_nonneg hA C) hd) hN
  have hi : 0 ≤ H * β := (Nat.cast_nonneg J).trans hJ
  calc
    _ ≤ v * (c20 A C * δ * N) * (4 * K) * (H * β) +
        v^2 * (c20 A C * δ * N) * (64 * D * 1) * (H * β) := by
      unfold budget5
      gcongr
    _ = _ := by unfold c5v; ring

theorem budget3_le_v (hn : 0 ≤ n) (hnV : n ≤ v) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (C : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hJ : (J : ℝ) ≤ H * β) :
    budget3 n (c20 A C * δ * N) D K δ J ≤ c3v v H A C D K * δ * (N * β) := by
  have hv := hn.trans hnV
  have hw : 0 ≤ c20 A C * δ * N := mul_nonneg (mul_nonneg (c20_nonneg hA C) hd) hN
  have hi : 0 ≤ H * β := (Nat.cast_nonneg J).trans hJ
  calc
    _ ≤ n * (c20 A C * δ * N) * (K + 2 * D * δ) * (H * β) := by
      unfold budget3
      exact mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ v * (c20 A C * δ * N) * (K + 2 * D * 1) * (H * β) := by
      gcongr
    _ = _ := by unfold c3v; ring

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup V]
    {F : Ω → V}

theorem Estimate.item5_scale_v
    (h : Estimate P F (budget5 n (c20 A C * δ * Nn L) D K δ J))
    (hn : 0 ≤ n) (hnV : n ≤ v) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hJ : (J : ℝ) ≤ H * β) :
    Estimate P F (c5v v H A C D K * δ * (Nn L * β)) :=
  h.mono (budget5_le_v hn hnV (by unfold Nn; positivity) hA C hD hK hd hd1 hJ)

theorem Estimate.third_scale_v
    (h : Estimate P F (budget3 n (c20 A C * δ * Nn L) D K δ J))
    (hn : 0 ≤ n) (hnV : n ≤ v) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hJ : (J : ℝ) ≤ H * β) :
    Estimate P F (c3v v H A C D K * δ * (Nn L * β)) :=
  h.mono (budget3_le_v hn hnV (by unfold Nn; positivity) hA C hD hK hd hd1 hJ)

variable [NeZero L] {α γ : Type*} [Countable γ] {Q : HR.Path L}
    {B : Book L Q.J α} {R : Book L Q.J γ} {U : Shifts Q.J} {f : Link L → HI.Site L → ℝ}

/-- End-to-end item 5 in HY.CovItems form for complex differentiated
coefficients. The same argument for real coefficients uses item5_all,
Estimate.item5_scale_v and Estimate.cov5 directly. -/
theorem item5_cov_v {X : Single L Q.J Q.Ω ℂ} (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 3 δ) {Y : γ → Double L Q.J Q.Ω ℂ}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (4 * count Q i k ω) (X k i ω))
    (hn : ∀ a k l i j, AEStronglyMeasurable (Y a k l i j) Q.ℙ)
    (hy : ∀ a k l i j, ∀ᵐ ω ∂Q.ℙ, AACorr R D a B f A U k l i j (Y a k l i j ω))
    (hu : (U.card : ℝ) ≤ v) (hd1 : δ ≤ 1) (hH : 0 ≤ H) (hJ : (Q.J : ℝ) ≤ H * β)
    (hβ : 0 ≤ β) {T : Fin 11 → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (ht : T 4 = ∫ ω, (item5Value X (fun k l i j ω => ∑' a, Y a k l i j ω) ω).re ∂Q.ℙ) :
    T 4 ≤ c5v v H A C D K * δ * (Nn L * β + S) := by
  have hmain := item5_all d h hD hr (Y := Y) hm hx hn hy
  have he := hmain.item5_scale_v (Nat.cast_nonneg _) hu d.mass hD h.pos d.small hd1 hJ
  exact he.real_part.cov5 ht (c5v_nonneg ((Nat.cast_nonneg _).trans hu) hH d.mass C hD h.pos) le_rfl d.small hβ hS

theorem third_h19_v {X : Single L Q.J Q.Ω ℂ} (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 0 δ) {Z : γ → Single L Q.J Q.Ω ℂ}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ, Packet (Sample B f A U k k i i) (count Q i k ω) (X k i ω))
    (hn : ∀ a k i, AEStronglyMeasurable (Z a k i) Q.ℙ)
    (hz : ∀ a k i, ∀ᵐ ω ∂Q.ℙ, LCorr R D a B f A U k i (Z a k i ω))
    (hu : (U.card : ℝ) ≤ v) (hd1 : δ ≤ 1) (hJ : (Q.J : ℝ) ≤ H * β) :
    |∫ ω, (thirdValue X (fun k i ω => ∑' a, Z a k i ω) ω).re ∂Q.ℙ| ≤
      c3v v H A C D K * δ * (Nn L * β) := by
  have hmain := third_all d h hD hr (Z := Z) hm hx hn hz
  have he := hmain.third_scale_v (Nat.cast_nonneg _) hu d.mass hD h.pos d.small hd1 hJ
  exact he.real_part.abs_integral

theorem item5_cov_real_v {X : Single L Q.J Q.Ω ℝ} (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 3 δ) {Y : γ → Double L Q.J Q.Ω ℝ}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (4 * count Q i k ω) (X k i ω))
    (hn : ∀ a k l i j, AEStronglyMeasurable (Y a k l i j) Q.ℙ)
    (hy : ∀ a k l i j, ∀ᵐ ω ∂Q.ℙ, AACorr R D a B f A U k l i j (Y a k l i j ω))
    (hu : (U.card : ℝ) ≤ v) (hd1 : δ ≤ 1) (hH : 0 ≤ H) (hJ : (Q.J : ℝ) ≤ H * β)
    (hβ : 0 ≤ β) {T : Fin 11 → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (ht : T 4 = ∫ ω, (item5Value X (fun k l i j ω => ∑' a, Y a k l i j ω) ω) ∂Q.ℙ) :
    T 4 ≤ c5v v H A C D K * δ * (Nn L * β + S) := by
  have hmain := item5_all d h hD hr (Y := Y) hm hx hn hy
  have he := hmain.item5_scale_v (Nat.cast_nonneg _) hu d.mass hD h.pos d.small hd1 hJ
  exact he.cov5 ht (c5v_nonneg ((Nat.cast_nonneg _).trans hu) hH d.mass C hD h.pos) le_rfl d.small hβ hS

theorem third_h19_real_v {X : Single L Q.J Q.Ω ℝ} (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 0 δ) {Z : γ → Single L Q.J Q.Ω ℝ}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ, Packet (Sample B f A U k k i i) (count Q i k ω) (X k i ω))
    (hn : ∀ a k i, AEStronglyMeasurable (Z a k i) Q.ℙ)
    (hz : ∀ a k i, ∀ᵐ ω ∂Q.ℙ, LCorr R D a B f A U k i (Z a k i ω))
    (hu : (U.card : ℝ) ≤ v) (hd1 : δ ≤ 1) (hJ : (Q.J : ℝ) ≤ H * β) :
    |∫ ω, (thirdValue X (fun k i ω => ∑' a, Z a k i ω) ω) ∂Q.ℙ| ≤
      c3v v H A C D K * δ * (Nn L * β) := by
  have hmain := third_all d h hD hr (Z := Z) hm hx hn hz
  have he := hmain.third_scale_v (Nat.cast_nonneg _) hu d.mass hD h.pos d.small hd1 hJ
  exact he.abs_integral

end FH.J86.E

#print axioms FH.J86.E.c5v_nonneg
#print axioms FH.J86.E.c3v_nonneg
#print axioms FH.J86.E.budget5_le_v
#print axioms FH.J86.E.budget3_le_v
#print axioms FH.J86.E.Estimate.item5_scale_v

#print axioms FH.J86.E.Estimate.third_scale_v

#print axioms FH.J86.E.item5_cov_v
#print axioms FH.J86.E.third_h19_v
#print axioms FH.J86.E.item5_cov_real_v
#print axioms FH.J86.E.third_h19_real_v
