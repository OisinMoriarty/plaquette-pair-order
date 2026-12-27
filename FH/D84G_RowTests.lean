import FH.D84G_Direction

/-! The finite set of second probe tests actually used by (H16).
There is no quantifier over arbitrary spatial directions or partitions. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {k d j : ℕ} {w : Link L → ℝ}
    {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {M η δ₀ : ℝ}

/-- One second rate test at |w|. The exact response bound is required only
after summing over the diagonal rectangles of the finest partition. -/
def FineTest (Q : Path L) (k : ℕ) (w : Link L → ℝ) (d : ℕ) (M η δ₀ : ℝ) : Prop :=
  ∃ (a : ℕ → Q.Ω → ℝ) (e : ℕ → ℝ),
    (∀ᵐ ω ∂Q.ℙ, ∀ m < 2^d, |a m ω| ≤
      Q.X Q.Dl (fun i => |w i|) k (tick d m) (tick d (m+1)) ω) ∧
    (∑ m ∈ Finset.range (2^d), e m) ≤ M * ((2:ℝ)^d)⁻¹ * (∑ i, |w i|)^2 ∧
    D84P.SecondJet Q M η δ₀ (2^d) (fun i => |w i|) e (fun m ω =>
      (Q.X Q.K (fun i => |w i|) k (tick d m) (tick d (m+1)) ω + a m ω)^2 -
        Q.X Q.K (fun i => w i ^ 2) k (tick d m) (tick d (m+1)) ω)

/-- A single signed probe direction on one dyadic partition. The sign
is required only for the total exact response. -/
def CurrentTest (Q : Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (k : ℕ) (w : Link L → ℝ) (j : ℕ) (M η δ₀ : ℝ) : Prop :=
  ∃ (b : ℕ → Link L → Q.Ω → ℝ) (e : ℕ → ℝ),
    (∀ᵐ ω ∂Q.ℙ, ∀ m < 2^j, ∀ i, b m i ω ≤ 4 * Q.inc Q.K i k (tick j m) (tick j (m+1)) ω) ∧
    0 ≤ (∑ m ∈ Finset.range (2^j), e m) ∧
    D84P.SecondJet Q M η δ₀ (2^j) w e (fun m ω =>
      -(Q.X F w k (tick j m) (tick j (m+1)) ω)^2 + ∑ i, w i ^ 2 * b m i ω)

/-- No first moments, square integrals, or maxima of the target processes
are assumed here. Only full variation in the two tested directions is used. -/
structure RowTests (Q : Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
    (k : ℕ) (w : Link L → ℝ) (d : ℕ) (M η δ₀ : ℝ) : Prop where
  full₁ : ∀ᵐ ω ∂Q.ℙ, Q.X Q.Dl (fun i => |w i|) k 0 1 ω ≤ M * ∑ i, |w i|
  full₂ : ∀ᵐ ω ∂Q.ℙ, Q.X Q.Dl (fun i => w i ^ 2) k 0 1 ω ≤ M * ∑ i, w i ^ 2
  diagonal : DiagonalTest Q k w M η
  fine : FineTest Q k w d M η δ₀
  current : ∀ j ≤ d, CurrentTest Q F k w j M η δ₀

/-- The complete local probe identities supply exactly these tests. -/
theorem row_of_probes (w : Link L → ℝ) (hF : F = Q.A ∨ F = Q.C)
    (hM : 0 ≤ M) (hd : δ₀ ≤ 1) (hhalf : ((2:ℝ)^d)⁻¹ ≤ 1/2)
    (hp : D84P.Probes Q k M η δ₀) : RowTests Q F k w d M η δ₀ := by
  obtain ⟨E, hI, hE⟩ := hp
  have hfull (u : Link L → ℝ) (hu : ∀ i, 0 ≤ u i) :
      ∀ᵐ ω ∂Q.ℙ, Q.X Q.Dl u k 0 1 ω ≤ M * ∑ i, u i := by
    filter_upwards [hI.full] with ω hω
    rw [mul_comm M, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((hω i).trans (mul_le_of_le_one_right hM hd)) (hu i)
  refine ⟨hfull _ (fun _ => abs_nonneg _), hfull _ (fun _ => sq_nonneg _),
    diagonal_of_first w (fun i => ⟨E.one i, hE.one i, hI.first i⟩), ?_, ?_⟩
  · obtain ⟨a, ha, hj⟩ := hI.count (fun i => |w i|) _ _ _
      (fun _ => abs_nonneg _) hhalf (tick_part d)
    let e := fun m => E.count (fun i => |w i|) (tick d m) (tick d (m+1))
    have he := D84P.exact_sum hM (tick_part d) (fun i => |w i|) e (by
      intro m hm
      obtain ⟨h0,h1,h2⟩ := D84P.part_in (tick_part d) hm
      exact hE.count _ _ _ h0 h1 h2 ((tick_step d m).le.trans hhalf))
    simp only [abs_abs, sq_abs] at ha he hj
    exact ⟨a, e, ha, he, hj⟩
  · intro j _
    obtain ⟨b, hb⟩ : ∃ b, F = D84P.field Q b := hF.elim (fun h => ⟨true, h⟩)
      (fun h => ⟨false, h⟩)
    obtain ⟨a, ha, hj⟩ := hI.signed b w _ _ _ (tick_part j)
    rw [← hb] at hj
    refine ⟨a, _, ha, ?_, hj⟩
    refine Finset.sum_nonneg fun m hm => ?_
    obtain ⟨h0,h1,h2⟩ := D84P.part_in (tick_part j) (Finset.mem_range.mp hm)
    exact hE.signed b w _ _ h0 h1 h2

#print axioms row_of_probes

end FH.HR.D84G
