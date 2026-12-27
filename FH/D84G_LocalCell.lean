import FH.D84G_LocalJets

/-! Local H.10. The maximal bound even allows separate null sets for the
finitely many modulus tests. It keeps one common set for the bare path. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {G : Set Q.Ω}
  {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {C B M S ρ η δ₀ R₀ Cs cs νt : ℝ}

/-- Direct (H16) with no assumptions on any other cell. For fixed ρ
the modulus is used only almost surely on finitely many complete bins. -/
theorem H16_local (hQ : LocalWf Q k) (hF : F = Q.A ∨ F = Q.C)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hd : δ₀ ≤ 1) (hp : D84P.Probes Q k M η δ₀)
    (w : Link L → ℝ) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hv : let d := rowDepth Cs cs νt ρ
          ∀ i m, m < 2^d → ∀ᵐ ω ∂Q.ℙ, Q.inc Q.Dl i k (tick d m) (tick d (m+1)) ω ≤
            varpi Cs cs νt δ₀ R₀ ((2:ℝ)^d)⁻¹) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (rowPrice M S Cs cs νt * Real.log (2 + ρ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i^2)) := by
  obtain ⟨G, hg, hP⟩ := hQ.realize
  have hf := keep_field k G hF
  have ht := row_of_probes w hf hM hd (clock_mesh hCs hcs hν hρ).1 (keep_probes hg hp)
  refine keep_sup hg (H16_row hP hf hM hd hS hρ hCs hcs hν hw hη ht ?_)
  refine weighted_of_varpi (δ₀ := δ₀) (R₀ := R₀) w hCs hcs hν hρ ?_
  intro d i m hm
  filter_upwards [hg, hv i m hm] with ω hω hω'
  exact (keep_inc Q.Dl i k _ _ hω).le.trans hω'

omit [NeZero L] in
theorem keep_modulus (hQ : LocalWf Q k) (h : Modulus Q k Cs cs νt δ₀ R₀) (G : Set Q.Ω) :
    Modulus (localPath Q k G) k Cs cs νt δ₀ R₀ := by
  letI := hQ.prob
  intro i ω s t hs hst ht hu
  by_cases hω : ω ∈ G
  · exact (keep_inc Q.Dl i k s t hω).le.trans (h i ω s t hs hst ht hu)
  · obtain ⟨ω', hv⟩ := hQ.valid.exists
    simp only [Path.inc, localPath, keep, Set.indicator_of_notMem hω, sub_zero]
    exact (hv i s t hs hst.le ht).2.1.trans (h i ω' s t hs hst ht hu)

/-- The partition integrals on the chosen representative have exactly
the original values. No exchange of limit and integral is involved. -/
theorem keep_sum (hg : ∀ᵐ ω ∂Q.ℙ, ω ∈ G) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (w : Link L → ℝ) (k n : ℕ) (τ : ℕ → ℝ) :
    (∑ m ∈ Finset.range n, ∫ ω, (Q.X F w k (τ m) (τ (m+1)) ω)^2 ∂Q.ℙ) =
    ∑ m ∈ Finset.range n, ∫ ω,
      ((localPath Q k G).X (keep Q k G F) w k (τ m) (τ (m+1)) ω)^2 ∂Q.ℙ := by
  refine Finset.sum_congr rfl fun m _ => integral_congr_ae ?_
  filter_upwards [hg] with ω hω
  exact congrArg (· ^ 2) (keep_X F w k _ _ hω).symm

theorem keep_cell (hg : ∀ᵐ ω ∂Q.ℙ, ω ∈ G)
    (h : Cell (localPath Q k G) k C B cs νt δ₀ R₀ η) :
    Cell Q k C B cs νt δ₀ R₀ η := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.1 i)
    filter_upwards [hg] with ω hω
    exact (keep_inc Q.K i k 0 1 hω).symm
  · intro w n τ δ hw hd p
    exact (keep_sum hg Q.K w k n τ).le.trans (h.2.1 w n τ δ hw hd p)
  · intro F hF
    obtain ⟨hs, hmax⟩ := h.2.2 _ (keep_field k G hF)
    exact ⟨fun w n τ δ p => (keep_sum hg F w k n τ).le.trans (hs w n τ δ p),
      fun w ρ hρ hρL hw => keep_sup hg (hmax w ρ hρ hρL hw)⟩

/-- All four estimates under the local path assumptions on k alone. -/
theorem cell_local (hQ : LocalWf Q k) (hM : 0 ≤ M) (hC : 13*M ≤ C)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη₀ : 0 ≤ η) (hη : η ≤ (Nn L ^ 40)⁻¹) (hd : δ₀ ≤ 1)
    (hmod : Modulus Q k Cs cs νt δ₀ R₀) (hp : D84P.Probes Q k M η δ₀)
    (hB : common C Cs cs νt ≤ B) : Cell Q k C B cs νt δ₀ R₀ η := by
  obtain ⟨G, hg, hP⟩ := hQ.realize
  exact keep_cell hg (cell hP hM hC hCs hcs hν hη₀ hη hd
    (keep_modulus hQ hmod G) (keep_probes hg hp) hB)

#print axioms H16_local
#print axioms keep_modulus
#print axioms keep_sum
#print axioms keep_cell
#print axioms cell_local

end FH.HR.D84G
