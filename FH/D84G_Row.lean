import FH.D84G_RowBound

/-! A direct route to (H16) without a need to instantiate a full family
of probes. All the mesh choices and constants here are numerical. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {w : Link L → ℝ}
    {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {M η δ₀ S ρ Cs cs νt R₀ : ℝ}

/-- Chosen level for the directional proof. -/
def rowDepth (Cs cs νt ρ : ℝ) := D84C.depth Cs cs (min νt 4) ρ

/-- Enough variation budget after paying the width of a finest bin. -/
def rowVariation (Cs cs νt ρ : ℝ) : ℝ :=
  ((2+ρ)^4)⁻¹ - ((2:ℝ)^rowDepth Cs cs νt ρ)⁻¹

/-- Fixed before any of R₀, ε, L, ρ and the path. -/
def rowPrice (M S Cs cs νt : ℝ) : ℝ :=
  rowFactor M S * D84C.depthCost Cs cs (min νt 4)

theorem rowVariation_nonneg (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt) (hρ : 1 ≤ ρ) :
    0 ≤ rowVariation Cs cs νt ρ := by
  have hs := (clock_mesh hCs hcs hν hρ).2.2 0 0 _ (by positivity) le_rfl
  exact sub_nonneg.mpr ((le_add_of_nonneg_right
    (D84C.varpi_nonneg hCs.le le_rfl (by positivity))).trans hs)

/-- The modulus at complete bins suffices, separately almost surely for
each link and bin. In particular the H.9 hypothesis supplies this test. -/
theorem weighted_of_varpi (w : Link L → ℝ)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt) (hρ : 1 ≤ ρ)
    (h : let d := rowDepth Cs cs νt ρ
         ∀ i m, m < 2^d → ∀ᵐ ω ∂Q.ℙ, Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤
           varpi Cs cs νt δ₀ R₀ ((2:ℝ)^d)⁻¹) :
    WeightedVariation Q k w (rowDepth Cs cs νt ρ) (rowVariation Cs cs νt ρ) := by
  have hs := (clock_mesh hCs hcs hν hρ).2.2 δ₀ R₀ _ (by positivity) le_rfl
  refine weighted_of_bins w (fun i m hm => ?_)
  filter_upwards [h i m hm] with ω hω
  exact hω.trans (le_sub_iff_add_le'.mpr hs)

/-- The local H.9 test gives the particular weighted variation premise. -/
theorem weighted_of_modulus (w : Link L → ℝ)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt) (hρ : 1 ≤ ρ)
    (hmod : Modulus Q k Cs cs νt δ₀ R₀) :
    WeightedVariation Q k w (rowDepth Cs cs νt ρ) (rowVariation Cs cs νt ρ) :=
  weighted_of_varpi (δ₀ := δ₀) (R₀ := R₀) w hCs hcs hν hρ fun i m hm =>
    Filter.Eventually.of_forall fun ω =>
      D84F.fine_dl hmod (clock_mesh hCs hcs hν hρ).1 i ω m hm

/-- (H16) from the finitely many directional probe identities and one
weighted variation test per finest bin. No all-partition moment bounds
or separate count integrability assumptions are required. -/
theorem H16_row (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C) (hM : 0 ≤ M) (hd : δ₀ ≤ 1)
    (hS : 0 ≤ S) (hρ : 1 ≤ ρ) (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hη : η ≤ (Nn L ^ 40)⁻¹)
    (ht : RowTests Q F k w (rowDepth Cs cs νt ρ) M η δ₀)
    (hv : WeightedVariation Q k w (rowDepth Cs cs νt ρ) (rowVariation Cs cs νt ρ)) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (rowPrice M S Cs cs νt * Real.log (2 + ρ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i^2)) := by
  have hk := (clock_mesh hCs hcs hν hρ).2.1
  have hl := D84C.one_le_log hρ
  have he := Real.rpow_le_rpow_of_exponent_le hl (exponent_le hν)
  have hb := hk.trans (mul_le_mul_of_nonneg_left he (D84C.depthCost_pos _ _ _).le)
  have h := ht.bound hQ hF hM hd hS hρ hw hη (rowVariation_nonneg hCs hcs hν hρ)
    (by unfold rowVariation; linarith) hv
  refine sup_mono h (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  unfold rowPrice
  rw [mul_assoc (rowFactor M S)]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

#print axioms rowVariation_nonneg
#print axioms weighted_of_varpi
#print axioms weighted_of_modulus
#print axioms H16_row

end FH.HR.D84G
