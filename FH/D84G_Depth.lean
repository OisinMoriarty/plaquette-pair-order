import FH.D84G_Bins
import FH.D84C_Cost

/-! H.10(d) at a prescribed grid. All costs are taken before the choice of
R₀ and ε. No upper cutoff in the radius is needed. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {w : Link L → ℝ} {k d : ℕ} {C S ρ η v : ℝ}

omit [NeZero L] in
theorem sup_mono {G : ℝ → ℝ → Q.Ω → ℝ} {a b : ℝ}
    (h : Q.SupL2 G a) (hab : a ≤ b) : Q.SupL2 G b := by
  obtain ⟨g, hi, hg, ha, he⟩ := h
  exact ⟨g, hi, hg, ha.trans hab, he.trans (pow_le_pow_left₀ ha hab 2)⟩

/-- The coefficient of the number of levels. C is a common bound in (b)
and (c). S controls the size of the support and may be chosen separately. -/
def factor (C S : ℝ) : ℝ :=
  Real.sqrt (8 * (3*C + (8 * (C*(S+3)) + 2*S)))

theorem factor_pos (hC : 0 < C) (hS : 0 ≤ S) : 0 < factor C S := by
  unfold factor
  positivity

private theorem total_cost {A B D E : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hA : A ≤ 3 * C * E) (hB : B ≤ C * (S+3) * E) (hD : D ≤ S * E) (d : ℕ) :
    8 * (((d:ℝ)+1)^2 * A + (8 * B + 2 * D)) ≤
      (factor C S * ((d:ℝ)+1) * Real.sqrt E)^2 := by
  have hd : 1 ≤ ((d:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hB' : 8 * B + 2 * D ≤ ((d:ℝ)+1)^2 * (8 * (C * (S+3) * E) + 2 * (S * E)) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 8))
      (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    exact le_mul_of_one_le_left (by positivity) hd
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hA (sq_nonneg ((d:ℝ)+1))) hB') (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  unfold factor
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE]
  ring

/-- Stripped version of (H16) before the mesh is chosen. Only the actual
dyadic partitions and the chosen spatial row are tested. -/
theorem at_depth (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hv : 0 ≤ v) (hsmall : ((2:ℝ)^d)⁻¹ + v ≤ ((2 + ρ)^4)⁻¹)
    (hDl : ∀ i ω m, m < 2^d → Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤ v)
    (hK : ∀ m < 2^d, Integrable
      (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ)
    (hA : ∀ j ≤ d, ∑ i ∈ Finset.range (2^j),
      ∫ ω, (Q.X F w k (tick j i) (tick j (i+1)) ω)^2 ∂Q.ℙ ≤
      C * ∑ i, w i ^ 2 + C * η * (∑ i, |w i|)^2)
    (hB : ∑ m ∈ Finset.range (2^d), ∫ ω,
      Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2 ∂Q.ℙ ≤
      C * ∑ i, w i ^ 2 + C * (((2:ℝ)^d)⁻¹ + v + η) * (∑ i, |w i|)^2) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (factor C S * ((d:ℝ)+1) * Real.sqrt (∑ i, w i^2)) := by
  obtain ⟨_, hi, hs, he⟩ := envelope_of_counts hQ hF hDl hK hA hB
  obtain ⟨ha, hb, hd⟩ := D84C.costs w hS hρ hw hη (by positivity) hv hsmall
  refine ⟨envelope Q F w k d v, hi, Filter.Eventually.of_forall hs,
    by unfold factor; positivity, he.trans (total_cost hC hS (by positivity) ?_ ?_ hd d)⟩
  · rw [mul_assoc C η]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hC)).trans_eq (by ring)
  · rw [mul_assoc C (((2:ℝ)^d)⁻¹ + v + η)]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hC)).trans_eq (by ring)

#print axioms sup_mono
#print axioms factor_pos
#print axioms at_depth

end FH.HR.D84G
