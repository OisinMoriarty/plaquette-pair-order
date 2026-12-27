import FH.D84G_Local

/-! Transport of genuine jet identities to the chosen representative.
Only the bare terms change, and only on a common null set. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k n : ℕ} {G : Set Q.Ω}
    {M η δ₀ : ℝ} {w : Link L → ℝ}

/-- Almost-everywhere equality of the effective terms preserves a
second jet, including the integrability premise. -/
theorem second_ae {e : ℕ → ℝ} {U V : ℕ → Q.Ω → ℝ}
    (h : D84P.SecondJet Q M η δ₀ n w e U)
    (he : ∀ᵐ ω ∂Q.ℙ, ∀ m < n, U m ω = V m ω) :
    D84P.SecondJet Q M η δ₀ n w e V := by
  obtain ⟨c, r, hc, hr, hi, hj⟩ := h
  have he' : (fun ω => ∑ m ∈ Finset.range n, (U m ω + D84P.quad w (c ω m))) =ᵐ[Q.ℙ]
      (fun ω => ∑ m ∈ Finset.range n, (V m ω + D84P.quad w (c ω m))) := by
    filter_upwards [he] with ω hω
    exact Finset.sum_congr rfl fun m hm => congrArg (· + _) (hω m (Finset.mem_range.mp hm))
  exact ⟨c, r, hc, hr, hi.congr he', hj.trans
    (congrArg (· + _) (integral_congr_ae he'))⟩

theorem keep_signed_X (b : Bool) (w : Link L → ℝ) (k : ℕ) (s t : ℝ) {ω : Q.Ω}
    (hω : ω ∈ G) :
    (localPath Q k G).X (D84P.field (localPath Q k G) b) w k s t ω =
      Q.X (D84P.field Q b) w k s t ω := by
  cases b
  · exact keep_X Q.C w k s t hω
  · exact keep_X Q.A w k s t hω

/-- The same exact responses work after clipping. -/
theorem keep_identities {E : D84P.Responses L} (hg : ∀ᵐ ω ∂Q.ℙ, ω ∈ G)
    (h : D84P.Identities Q k M η δ₀ E) :
    D84P.Identities (localPath Q k G) k M η δ₀ E := by
  constructor
  · filter_upwards [hg, h.full] with ω hω hv
    exact fun i => (keep_inc Q.Dl i k 0 1 hω).le.trans (hv i)
  · intro i
    obtain ⟨a, r, ha, hr, hi, he⟩ := h.first i
    have heq : (fun ω => Q.inc Q.K i k 0 1 ω + a ω) =ᵐ[Q.ℙ]
        (fun ω => (localPath Q k G).inc (localPath Q k G).K i k 0 1 ω + a ω) := by
      filter_upwards [hg] with ω hω
      exact congrArg (· + a ω) (keep_inc Q.K i k 0 1 hω).symm
    refine ⟨a, r, ?_, hr, hi.congr heq, he.trans (congrArg (· + r) (integral_congr_ae heq))⟩
    filter_upwards [hg, ha] with ω hω hω'
    exact hω'.trans_eq (keep_inc Q.Dl i k 0 1 hω).symm
  · intro u m τ δ hu hd p
    obtain ⟨a, ha, hj⟩ := h.count u m τ δ hu hd p
    refine ⟨a, ?_, second_ae hj ?_⟩
    · filter_upwards [hg, ha] with ω hω hv
      exact fun l hl => (hv l hl).trans_eq (keep_X Q.Dl _ k _ _ hω).symm
    · filter_upwards [hg] with ω hω
      intro l _
      exact congrArg₂ (fun x y => (x + a l ω)^2 - y)
        (keep_X Q.K u k _ _ hω).symm (keep_X Q.K (fun i => u i^2) k _ _ hω).symm
  · intro b u m τ δ p
    obtain ⟨a, ha, hj⟩ := h.signed b u m τ δ p
    refine ⟨a, ?_, second_ae hj ?_⟩
    · filter_upwards [hg, ha] with ω hω hv
      exact fun l hl i => (hv l hl i).trans_eq
        (congrArg (4 * ·) (keep_inc Q.K i k _ _ hω).symm)
    · filter_upwards [hg] with ω hω
      intro l _
      exact congrArg (fun x => -x^2 + ∑ i, u i^2 * a l i ω)
        (keep_signed_X b u k (τ l) (τ (l+1)) hω).symm

theorem keep_probes (hg : ∀ᵐ ω ∂Q.ℙ, ω ∈ G) (h : D84P.Probes Q k M η δ₀) :
    D84P.Probes (localPath Q k G) k M η δ₀ := by
  obtain ⟨E, hi, hb⟩ := h
  exact ⟨E, keep_identities hg hi, hb⟩

#print axioms second_ae
#print axioms keep_signed_X
#print axioms keep_identities
#print axioms keep_probes

end FH.HR.D84G
