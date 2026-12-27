/-
FH.E_Check: checks that the hypotheses of the Part E statements can be satisfied, and the edge defect of E.13 (line 1608).
-/
import FH.E_Use
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE
/-- (E1) holds for `|z|²` -/
theorem E1_sq : E1 sq 1 1 := by
  refine ⟨one_pos, ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩, fun z => by simp, fun z => by simp⟩
  simp only [sq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : t = 1 - s := by linarith
  subst h; nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x i - y i))]
/-- the data of E.4 exist, and then `0 ≤ 𝒞_λ < ∞` is not vacuous: the zero functional has cost `0` for every `λ` -/
theorem Dat_zero : Dat sq 1 1 (fun _ => 0) 0 1 :=
  ⟨E1_sq, ⟨le_rfl, by simp, by simp, by simp, by simp⟩, Or.inl rfl, by simp⟩
theorem conj_zero {q cq Cq} (h : E1 q cq Cq) : conj q 0 = 0 := by
  have h1 := conj_lo h 0; have h2 := conj_hi h 0
  rw [sq_zero', zero_div] at h1 h2; exact le_antisymm h2 h1
theorem Cl_zero_fun : Cl sq (fun _ => 0) 1 ⊤ = 0 := by
  have hn : Normal (fun _ => 0) fun _ => 0 := ⟨⟨measurable_const, by simp [sq, er]⟩, fun f _ => by simp [ip, dot]⟩
  refine le_antisymm ((Cl_top_le hn).trans (le_of_eq ?_)) (zero_le _)
  have h0 : conj sq 0 = 0 := conj_zero E1_sq
  unfold cost
  beta_reduce; rw [h0]; simp [er]

/-- **Edge defect of E.13.** The face points of `(0,0,1/2)` lie in half-open squares of two faces; no half-open square contains `(1,1,1/2)`.
So for a measure on `∂Q` with atoms on edges, `Σ_{P ∈ 𝒟₀} ω(P) ≠ ω(∂Q)`, and `Σ_{P ∈ 𝒟_j} |ω(P)| ≤ |ω|(∂Q)` may fail too. -/
def inFace (a : Face) (x : V) : Prop := ∃ p : P2, (∀ i, 0 ≤ p i ∧ p i < 1) ∧ fpt a p = x
theorem edge_twice : inFace (0, false) ![0, 0, 1 / 2] ∧ inFace (1, false) ![0, 0, 1 / 2] := by
  constructor
  · refine ⟨![0, 1 / 2], fun i => by fin_cases i <;> norm_num, ?_⟩
    funext i; fin_cases i <;> simp [fpt, lev] <;> rfl
  · refine ⟨![0, 1 / 2], fun i => by fin_cases i <;> norm_num, ?_⟩
    funext i; fin_cases i
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 3) (0 : ℝ) ![0, 1 / 2] 0
    · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 3) (0 : ℝ) ![0, 1 / 2]
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 3) (0 : ℝ) ![0, 1 / 2] 1
theorem edge_none (a : Face) : ¬ inFace a ![1, 1, 1 / 2] := by
  rintro ⟨p, hp, h⟩
  obtain ⟨i, b⟩ := a
  have h1 : lev b = (![1, 1, 1 / 2] : V) i := by
    rw [← h]; exact (Fin.insertNth_apply_same (α := fun _ => ℝ) i (lev b) p).symm
  have h2 : ∀ k, p k = (![1, 1, 1 / 2] : V) (i.succAbove k) := fun k => by
    rw [← h]; exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i (lev b) p k).symm
  have h3 := h2 0
  have h4 := (hp 0).2
  fin_cases i
  · have : p 0 = 1 := h3
    linarith
  · have : p 0 = 1 := h3
    linarith
  · have : p 0 = 1 := h3
    linarith

#print axioms Dat_zero
#print axioms Cl_zero_fun
#print axioms edge_twice
#print axioms edge_none
end FHE
