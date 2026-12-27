import FH.D84G_RowPath
import FH.D84G_RowMoments
import FH.D84G_Cell

/-! (H16) from one set of finite directional tests. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k d : ℕ} {w : Link L → ℝ}
    {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {M η δ₀ v S ρ : ℝ}

/-- Combine the two finite square functions after taking the one common
full-measure set. Each bin estimate comes with its own integrability. -/
theorem WeightedVariation.bound {A B D : ℝ} (h : WeightedVariation Q k w d v)
    (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hX : ∀ j ≤ d, (∀ m < 2^j, Integrable
      (fun ω => Q.X F w k (tick j m) (tick j (m+1)) ω ^ 2) Q.ℙ) ∧
      ∑ m ∈ Finset.range (2^j), ∫ ω,
        Q.X F w k (tick j m) (tick j (m+1)) ω ^ 2 ∂Q.ℙ ≤ A)
    (hK : ∀ m < 2^d, Integrable
      (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ)
    (hB : ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤ B)
    (hD : (v * ∑ i, |w i|)^2 ≤ D) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (Real.sqrt (8 * (((d:ℝ)+1)^2 * A + (8 * B + 2 * D)))) := by
  let f := grid Q F w k d
  let r := D84F.remainder Q w k d v
  obtain ⟨hfi, hfa⟩ := grid_L2 (fun j hj => (hX j hj).1) (fun j hj => (hX j hj).2)
  obtain ⟨_, hri, hrb⟩ := D84F.remainder_moment hQ hK hB v
  let g := fun ω => Real.sqrt (8 * (f ω ^ 2 + r ω ^ 2))
  have hg : (fun ω => g ω ^ 2) = (fun ω => 8 * (f ω ^ 2 + r ω ^ 2)) :=
    funext fun _ => Real.sq_sqrt (by positivity)
  refine ⟨g, ?_, ?_, Real.sqrt_nonneg _, ?_⟩
  · rw [hg]
    exact (hfi.add hri).const_mul _
  · filter_upwards [h.intervals hQ hF] with ω hω
    intro s t hs hst ht
    refine (hω s t hs hst ht).trans (Real.le_sqrt_of_sq_le ?_)
    change (2 * (f ω + r ω))^2 ≤ 8 * (f ω ^ 2 + r ω ^ 2)
    nlinarith [sq_nonneg (f ω - r ω)]
  · have hr := hrb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by norm_num)))
    have hbound := mul_le_mul_of_nonneg_left (add_le_add hfa hr) (by norm_num : (0:ℝ) ≤ 8)
    have hp : 0 ≤ 8 * ((∫ ω, f ω ^ 2 ∂Q.ℙ) + ∫ ω, r ω ^ 2 ∂Q.ℙ) :=
      mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _))
    rw [hg, integral_const_mul, integral_add hfi hri, Real.sq_sqrt (hp.trans hbound)]
    exact hbound

/-- Coefficient of the number of depths using the separate constants
in the rate and signed identities. -/
def rowFactor (M S : ℝ) : ℝ :=
  Real.sqrt (8 * (15*M + (8*((12+2*S)*M) + 2*S)))

private theorem row_cost {E : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) (hE : 0 ≤ E) (d : ℕ) :
    Real.sqrt (8 * (((d:ℝ)+1)^2 * (15*M*E) + (8 * ((12+2*S)*M*E) + 2 * (S*E)))) ≤
      rowFactor M S * ((d:ℝ)+1) * Real.sqrt E := by
  have hd : 1 ≤ ((d:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hb := le_mul_of_one_le_left
    (by positivity : 0 ≤ 8 * ((12+2*S)*M*E) + 2 * (S*E)) hd
  unfold rowFactor
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb)
    (by norm_num : (0:ℝ) ≤ 8))).trans_eq ?_
  rw [show 8 * (((d:ℝ)+1)^2 * (15*M*E) + ((d:ℝ)+1)^2 *
      (8 * ((12+2*S)*M*E) + 2 * (S*E))) =
      8 * (15*M + (8*((12+2*S)*M) + 2*S)) * ((d:ℝ)+1)^2 * E by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- A single chosen row. The time estimate may be given directly on
these bins, without a modulus for arbitrary real intervals. -/
theorem RowTests.bound (h : RowTests Q F k w d M η δ₀)
    (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (hM : 0 ≤ M) (hd : δ₀ ≤ 1)
    (hS : 0 ≤ S) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hv : 0 ≤ v)
    (hsmall : ((2:ℝ)^d)⁻¹ + v ≤ ((2 + ρ)^4)⁻¹)
    (hvar : WeightedVariation Q k w d v) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (rowFactor M S * ((d:ℝ)+1) * Real.sqrt (∑ i, w i^2)) := by
  obtain ⟨ha, hb, hr⟩ := D84C.costs w hS hρ hw hη (by positivity) hv hsmall
  obtain ⟨hi, hm⟩ := h.diagonal.moment hQ hM (eta_one hη) h.full₂
  obtain ⟨hK, ht⟩ := h.fine.moment hQ hM hd hv hi hm h.full₁ hvar.together
  have hc : ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤
      (12+2*S)*M * ∑ i, w i ^ 2 := by
    linarith only [ht, mul_le_mul_of_nonneg_left hb hM]
  have hf (i : Link L) (s : ℝ) (l : 0 ≤ s) (u : s ≤ 1) : Measurable (F i k s) := by
    rcases hF with rfl | rfl
    · exact (hQ.meas i k s l u).2.1
    · exact (hQ.meas i k s l u).2.2.1
  refine sup_mono (hvar.bound (A := 15*M * ∑ i, w i ^ 2) hQ hF ?_ hK hc hr)
    (row_cost hM hS (by positivity) d)
  intro j hj
  obtain ⟨b, e, hbare, he, hjet⟩ := h.current j hj
  obtain ⟨hi', hX⟩ := D84P.signed_test hQ hM hd (tick_part j) w F hf hi hm b hbare e he hjet
  exact ⟨hi', by linarith only [hX, mul_le_mul_of_nonneg_left ha hM]⟩

#print axioms WeightedVariation.bound
#print axioms RowTests.bound

end FH.HR.D84G
