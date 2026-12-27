import FH.D84G_Clock

/-! H.10(d) with the exact SupL2 conclusion of HR_Path. The proof is local
in the path, the cell and the field. No ambient slope range is assumed. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {k : ℕ} {C S Cs cs νt δ₀ R₀ η ρ : ℝ}

/-- Stronger logarithmic exponent, requiring only the weighted count moment
on the selected finest bins. The radius is arbitrary above one. -/
theorem H16_bins (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hmod : Modulus Q k Cs cs νt δ₀ R₀)
    (hcount : Counts Q k C η Cs cs νt δ₀ R₀) (hsign : Signed Q F k C η)
    (w : Link L → ℝ) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hK : let d := D84C.depth Cs cs (min νt 4) ρ
          ∀ m < 2^d, Integrable
            (fun ω => Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω ^ 2) Q.ℙ) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (price C S Cs cs νt * Real.log (2 + ρ) ^ (4 / min νt 4) * Real.sqrt (∑ i, w i^2)) := by
  let d := D84C.depth Cs cs (min νt 4) ρ
  let δ := ((2:ℝ)^d)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hhalf, hcost, hsmall⟩ := clock_mesh hCs hcs hν hρ
  have hv := D84P.value_nonneg hQ hmod hδ hhalf
  have hc := hcount (fun i => |w i|) _ _ _ (fun _ => abs_nonneg _) hhalf (tick_part d)
  simp only [sq_abs, abs_abs] at hc
  have hs := at_depth hQ hF hC hS hρ hw hη hv (hsmall δ₀ R₀ δ hδ le_rfl)
    (D84F.fine_dl hmod hhalf) hK (fun j _ => hsign w _ _ _ (tick_part j)) hc
  refine sup_mono hs (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  unfold price
  rw [mul_assoc (factor C S)]
  exact mul_le_mul_of_nonneg_left hcost (Real.sqrt_nonneg _)

/-- The precise (H16) conclusion for a single weight at a fixed point and
cell. It suffices that the single full-cell count at |w| has finite second
moment, with no separate integrability assumption on the signed current. -/
theorem H16_weighted (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hmod : Modulus Q k Cs cs νt δ₀ R₀)
    (hcount : Counts Q k C η Cs cs νt δ₀ R₀) (hsign : Signed Q F k C η)
    (w : Link L → ℝ) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hK : Integrable (fun ω => Q.X Q.K (fun i => |w i|) k 0 1 ω ^ 2) Q.ℙ) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (price C S Cs cs νt * Real.log (2 + ρ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i^2)) := by
  let d := D84C.depth Cs cs (min νt 4) ρ
  have hi (m : ℕ) (hm : m < 2^d) := D84F.count_sq_weighted hQ (fun i => |w i|) (k := k)
    (by simpa only [abs_abs] using hK) (tick_nonneg d m) (tick_mono d (Nat.le_succ m))
    (tick_le_one hm)
  refine sup_mono (H16_bins hQ hF hC hS hCs hcs hν hη hmod hcount hsign w hρ hw hi)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (D84C.one_le_log hρ) (exponent_le hν)) ?_)
      (Real.sqrt_nonneg _))
  exact mul_nonneg (Real.sqrt_nonneg _) (D84C.depthCost_pos _ _ _).le

/-- (H16) at an arbitrary admissible point and cell. The same proof works
for A and C. S is arbitrary and independent of the moment coefficient C.
In particular the statement covers ρ ≤ S L with S ≥ 100. -/
theorem H16 (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hmod : Modulus Q k Cs cs νt δ₀ R₀)
    (hcount : Counts Q k C η Cs cs νt δ₀ R₀) (hsign : Signed Q F k C η)
    (hK : ∀ i, Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ)
    (w : Link L → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (price C S Cs cs νt * Real.log (2 + ρ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i^2)) :=
  H16_weighted hQ hF hC hS hCs hcs hν hη hmod hcount hsign w hρ hw
    (D84F.full_count_sq hQ hK _)

#print axioms H16_bins
#print axioms H16_weighted
#print axioms H16

end FH.HR.D84G
