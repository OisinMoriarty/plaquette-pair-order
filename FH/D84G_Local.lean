import FH.D84G_Row

/-! A fixed-cell version of Path.Wf. Only the monotonicity and bare
comparisons at this cell are used. The null set is common to all real
times, so clipping outside one measurable set preserves the maximum. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {G : Set Q.Ω}
  {F : Link L → ℕ → ℝ → Q.Ω → ℝ}

/-- Deterministic requirements on a single history at the chosen cell. -/
def ValidAt (Q : Path L) (k : ℕ) (ω : Q.Ω) : Prop :=
  ∀ i s t, 0 ≤ s → s ≤ t → t ≤ 1 →
    0 ≤ Q.inc Q.K i k s t ω ∧ 0 ≤ Q.inc Q.Dl i k s t ω ∧
    |Q.inc Q.A i k s t ω| ≤ 2 * Q.inc Q.K i k s t ω + Q.inc Q.Dl i k s t ω ∧
    |Q.inc Q.C i k s t ω| ≤ 2 * Q.inc Q.K i k s t ω + Q.inc Q.Dl i k s t ω

/-- Neither laws on unused cells nor a choice of versions on a null set
of bad histories are required. -/
structure LocalWf (Q : Path L) (k : ℕ) : Prop where
  prob : IsProbabilityMeasure Q.ℙ
  meas : ∀ i s, 0 ≤ s → s ≤ 1 → Measurable (Q.K i k s) ∧ Measurable (Q.A i k s) ∧
    Measurable (Q.C i k s) ∧ Measurable (Q.Dl i k s)
  valid : ∀ᵐ ω ∂Q.ℙ, ValidAt Q k ω

omit [NeZero L] in
theorem local_wf (hQ : Q.Wf) (k : ℕ) : LocalWf Q k := by
  refine ⟨hQ.prob, fun i => hQ.meas i k, Filter.Eventually.of_forall ?_⟩
  intro ω i s t hs hst ht
  have h := hQ.mono i k ω s t hs hst ht
  exact ⟨h.1, h.2, hQ.bare i k ω s t hs hst ht⟩

/-- Use a single representative on the tested cell at every dummy cell
index, zeroed on the discarded histories. -/
def keep (Q : Path L) (k : ℕ) (G : Set Q.Ω)
    (F : Link L → ℕ → ℝ → Q.Ω → ℝ) : Link L → ℕ → ℝ → Q.Ω → ℝ :=
  fun i _ t => G.indicator (F i k t)

def localPath (Q : Path L) (k : ℕ) (G : Set Q.Ω) : Path L :=
  { Q with K := keep Q k G Q.K, A := keep Q k G Q.A,
           C := keep Q k G Q.C, Dl := keep Q k G Q.Dl }

omit [NeZero L] in
theorem keep_inc (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (i : Link L) (k : ℕ) (s t : ℝ)
    {ω : Q.Ω} (hω : ω ∈ G) :
    (localPath Q k G).inc (keep Q k G F) i k s t ω = Q.inc F i k s t ω := by
  simp only [Path.inc, keep, Set.indicator_of_mem hω]

theorem keep_X (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (w : Link L → ℝ) (k : ℕ) (s t : ℝ)
    {ω : Q.Ω} (hω : ω ∈ G) :
    (localPath Q k G).X (keep Q k G F) w k s t ω = Q.X F w k s t ω := by
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (keep_inc F i k s t hω)

omit [NeZero L] in
theorem keep_field (k : ℕ) (G : Set Q.Ω) (hF : F = Q.A ∨ F = Q.C) :
    keep Q k G F = (localPath Q k G).A ∨ keep Q k G F = (localPath Q k G).C := by
  rcases hF with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [NeZero L] in
theorem LocalWf.realize (h : LocalWf Q k) :
    ∃ G : Set Q.Ω, (∀ᵐ ω ∂Q.ℙ, ω ∈ G) ∧ (localPath Q k G).Wf := by
  obtain ⟨N, hs, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h.valid)
  have good (ω : Q.Ω) (hω : ω ∈ Nᶜ) : ValidAt Q k ω :=
    by_contra fun hbad => hω (hs hbad)
  refine ⟨Nᶜ, mem_ae_iff.mpr (by change Q.ℙ Nᶜᶜ = 0; rw [compl_compl, hn]), h.prob, ?_, ?_, ?_⟩
  · intro i j ω s t h₀ h₁ h₂
    by_cases hω : ω ∈ Nᶜ
    · have hv := good ω hω i s t h₀ h₁ h₂
      simp only [Path.inc, localPath, keep, Set.indicator_of_mem hω]
      exact ⟨hv.1, hv.2.1⟩
    · simp [Path.inc, localPath, keep, Set.indicator_of_notMem hω]
  · intro i j s h₀ h₁
    obtain ⟨hk, ha, hc, hd⟩ := h.meas i s h₀ h₁
    exact ⟨hk.indicator hm.compl, ha.indicator hm.compl, hc.indicator hm.compl,
      hd.indicator hm.compl⟩
  · intro i j ω s t h₀ h₁ h₂
    by_cases hω : ω ∈ Nᶜ
    · have hv := good ω hω i s t h₀ h₁ h₂
      simp only [Path.inc, localPath, keep, Set.indicator_of_mem hω]
      exact hv.2.2
    · simp [Path.inc, localPath, keep, Set.indicator_of_notMem hω]

/-- Transfer of the simultaneous interval statement uses one event. -/
theorem keep_sup {w : Link L → ℝ} {b : ℝ} (hg : ∀ᵐ ω ∂Q.ℙ, ω ∈ G)
    (h : (localPath Q k G).SupL2
      (fun s t ω => (localPath Q k G).X (keep Q k G F) w k s t ω) b) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω) b := by
  obtain ⟨g, hi, hs, hb, he⟩ := h
  refine ⟨g, hi, ?_, hb, he⟩
  filter_upwards [hg, hs] with ω hω hω'
  intro s t h0 h1 h2
  rw [← keep_X F w k s t hω]
  exact hω' s t h0 h1 h2

#print axioms local_wf
#print axioms keep_inc
#print axioms keep_X
#print axioms keep_field
#print axioms LocalWf.realize
#print axioms keep_sup

end FH.HR.D84G
