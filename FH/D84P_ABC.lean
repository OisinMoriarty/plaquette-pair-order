/-
H.10(a–c) from first and second probe identities at one fixed point and
cell.  The microscopic constant C may be enlarged freely before R₀ and ε.
-/
import FH.D84P_Count
import FH.D84P_Signed

open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84P

variable {L : ℕ} [NeZero L] {Q : Path L} {k : ℕ} {M η δ₀ Cs cs νt R₀ C : ℝ}

/-- The three H.10 estimates, with the integrability needed to start the
maximal argument.  The bound on C depends only on the microscopic budget M.
No lower bound on L beyond the nonzero-size convention is used here. -/
theorem abc_of (hQ : Q.Wf) (hM : 0 ≤ M) (hη₀ : 0 ≤ η) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (hC : 13*M ≤ C) (hmod : D84G.Modulus Q k Cs cs νt δ₀ R₀)
    (hp : Probes Q k M η δ₀) :
    D84G.Mean Q k C ∧ D84G.Counts Q k C η Cs cs νt δ₀ R₀ ∧
    (∀ F, (F = Q.A ∨ F = Q.C) → D84G.Signed Q F k C η) ∧
    ∀ i, Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ := by
  refine ⟨?_, ?_, ?_, full_square hQ hM hη hd hmod hp⟩
  · intro i
    exact ((first_mean hQ hM hη hd hp).2 i).trans (by linarith)
  · intro w n τ δ hw hδ p
    have hpos := mesh_pos p
    have hv := value_nonneg hQ hmod hpos hδ
    have ha : 0 ≤ δ + varpi Cs cs νt δ₀ R₀ δ + η := by positivity
    refine (count_partition hQ hM hη hd hmod hp p hδ w hw).2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha)
        (sq_nonneg _)
  · intro F hF w n τ δ p
    refine (signed_partition hQ hM hη hd hp p F hF w).2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hη₀)
        (sq_nonneg _)

/-- A common choice for use with an arbitrary prescribed support and radius
coefficient.  For instance one may take C = max 100 (20*M). -/
theorem abc (hQ : Q.Wf) (hM : 1 ≤ M) (hη₀ : 0 ≤ η) (hη : η ≤ 1) (hd : δ₀ ≤ 1)
    (hC : 20*M ≤ C) (hmod : D84G.Modulus Q k Cs cs νt δ₀ R₀)
    (hp : Probes Q k M η δ₀) :
    D84G.Mean Q k C ∧ D84G.Counts Q k C η Cs cs νt δ₀ R₀ ∧
    (∀ F, (F = Q.A ∨ F = Q.C) → D84G.Signed Q F k C η) ∧
    ∀ i, Integrable (fun ω => Q.inc Q.K i k 0 1 ω ^ 2) Q.ℙ :=
  abc_of hQ (by linarith) hη₀ hη hd (by linarith) hmod hp

#print axioms abc_of
#print axioms abc

end FH.HR.D84P
