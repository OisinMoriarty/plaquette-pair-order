/- Aligned interior rectangle. All sides of the twenty-six remaining
   blocks are at least half a mesh, even for fractional time origins. -/
import FH.R8_QCut
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.R8 FH.R8.Q
variable {Q B : Box} {M L D : ℝ} {u w : ℕ} {n : ℕ × ℕ × ℕ}

structure Span (Q : Box) (L M : ℝ) : Prop where
  lo1 : L ≤ Q.L1
  lo2 : L ≤ Q.L2
  lo3 : L ≤ Q.len
  hi1 : (Q.L1 : ℝ) ≤ M
  hi2 : (Q.L2 : ℝ) ≤ M
  hi3 : Q.len ≤ M

lemma span_iff : (∀ x ∈ [(Q.L1 : ℝ), (Q.L2 : ℝ), Q.len], L ≤ x ∧ x ≤ M) ↔
    Span Q L M := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    exact ⟨a,c,e,b,d,f⟩
  · rintro ⟨a,c,e,b,d,f⟩
    exact ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩

structure Axis (l u : ℝ) (k : ℕ) : Prop where
  one : 1 ≤ k
  fit : 2*u + k*u ≤ l
  loss : l - k*u ≤ 3*u

lemma axis {u l : ℝ} (hu : 0 < u) (hl : 3*u ≤ l) : ∃ k, Axis l u k := by
  let k := ⌊l/u⌋₊ - 2
  have h3 : 3 ≤ ⌊l/u⌋₊ := Nat.le_floor (by push_cast; exact (le_div_iff₀ hu).2 hl)
  have e : (⌊l/u⌋₊ : ℝ) = k + 2 := by exact_mod_cast (show ⌊l/u⌋₊ = k + 2 by omega)
  have h1 := Nat.floor_le (show 0 ≤ l/u from div_nonneg (by linarith) hu.le)
  have h2 := Nat.lt_floor_add_one (l/u)
  rw [e, le_div_iff₀ hu] at h1
  rw [e, div_lt_iff₀ hu] at h2
  exact ⟨k, by omega, by linarith, by linarith⟩

structure Align (B : Box) (u : ℕ) (n : ℕ × ℕ × ℕ) : Prop where
  pos : 0 < n.1 ∧ 0 < n.2.1 ∧ 0 < n.2.2
  d1 : B.L1 = n.1 * u
  d2 : B.L2 = n.2.1 * u
  d3 : B.len = n.2.2 * (u : ℝ)
  corner : ∃ r s t : ℤ, B.x1 = b₀ * r ∧ B.x2 = b₀ * s ∧ B.t0 = (b₀ : ℝ) * t

lemma zaxis (x : ℤ) {m k : ℕ} (hu : 512 ≤ u) (h : Axis m u k) :
    ∃ a : ℕ → ℕ, (∑ i ∈ Finset.range 3, a i) = m ∧
      (∀ i, (u : ℝ) / 2 ≤ a i) ∧ a 1 = k * u ∧ ∃ r : ℤ, x + a 0 = (b₀ : ℤ) * r :=
  axis_Z x hu (Nat.le_mul_of_pos_left _ h.one) (by exact_mod_cast h.fit)

theorem frame (hu : 512 ≤ u) (h1' : Axis Q.L1 u n.1) (h2' : Axis Q.L2 u n.2.1)
    (h3' : Axis Q.len u n.2.2) :
    ∃ (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), FHGR.Div Q.L1 Q.L2 Q.len trip a1 a2 a3 ∧
      (∀ i ∈ FHGR.grid trip, F8.Large (FHGR.gbox Q a1 a2 a3 i) ((u : ℝ) / 2)) ∧
      Align (FHGR.gbox Q a1 a2 a3 mid) u n ∧ Interior (FHGR.gbox Q a1 a2 a3 mid) Q := by
  obtain ⟨a1, e1, h1, t1, r, hr⟩ := zaxis Q.x1 hu h1'
  obtain ⟨a2, e2, h2, t2, s, hs⟩ := zaxis Q.x2 hu h2'
  have hu' : (512 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨a3, e3, h3, t3, t, ht⟩ := axis_R Q.t0 hu'
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast h3'.one)) h3'.fit
  have one : 1 ≤ (u : ℝ) / 2 := by linarith
  have d : FHGR.Div Q.L1 Q.L2 Q.len trip a1 a2 a3 :=
    ⟨by decide, e1, e2, e3, fun i _ => by exact_mod_cast one.trans (h1 i),
        fun i _ => by exact_mod_cast one.trans (h2 i), fun i _ => one.trans (h3 i)⟩
  refine ⟨a1, a2, a3, d, fun i hi => ⟨h1 _, h2 _, ?_⟩, ?_, ?_⟩
  · rw [FHGR.gbox_len d hi]
    exact h3 _
  · exact ⟨⟨h1'.one,h2'.one,h3'.one⟩, t1, t2, (FHGR.gbox_len d mid_in).trans t3, r, s, t,
        by simpa [FHGR.gbox, mid] using hr, by simpa [FHGR.gbox, mid] using hs,
        by simpa [FHGR.gbox, mid] using ht⟩
  · obtain ⟨x0, x2⟩ := at_mid h1 hu' e1
    obtain ⟨y0, y2⟩ := at_mid h2 hu' e2
    simp [Finset.sum_range_succ] at e3
    have E := FHGR.gbox_len (Q := Q) d mid_in
    constructor
    · simp [FHGR.gbox]; omega
    · simp [FHGR.gbox]; omega
    · simp [FHGR.gbox]; linarith [h3 0]
    · simp [FHGR.gbox]; omega
    · simp [FHGR.gbox]; omega
    · unfold Box.t1
      rw [E]
      simp [FHGR.gbox]
      linarith [h3 2]

end FH.J8
#print axioms FH.J8.frame
