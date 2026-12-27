/-
Q84_NeedUse. The local forms of Q84_NeedA control the discretized third and
fourth derivative with a constant that does not see the number of bins.
CONDITIONAL on Local3, Local4 (open).
-/
import FH.Q84_NeedA

open MeasureTheory FH.HI
noncomputable section
namespace FH.Q84.Need
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z

/-- only the coefficients which the test functions see are paid for -/
theorem con_on {α : Type} [Fintype α] (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) {M : Fin 4 → ℝ}
    (hp : ∀ i a, ‖p i a‖ ≤ M i) (ho : ∀ i, ‖o i‖ ≤ M i) (A : Jet α) (S : Slot α → Prop)
    (hS : ∀ v, ¬ S v → ∃ i, coef (p i) (o i) (v i) = 0) :
    ‖con p o A‖ ≤ (∏ i, M i) * ∑ v, if S v then ‖A v‖ else 0 := by
  rw [con_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  by_cases h : S v
  · rw [if_pos h, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_)
      (norm_nonneg _)
    cases v i with
    | none => exact ho i
    | some a => exact hp i a
  · obtain ⟨i, hi⟩ := hS v h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    simp

variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N m : ℕ} {η : ℝ}

theorem Local3.use (h : Local3 b ε μ P hor d J (T := T) c R₀ ρ τ O N η) {I : Fin m → Set ℝ}
    (hI : Bins J m I) (u : Fin m → T → ℝ) (hu : ∀ k t, 0 ≤ u k t ∧ u k t ≤ J)
    (p : Fin m → Fin 4 → Coord T (Pl d) (Fin m × E) → ℂ) (o : Fin m → Fin 4 → ℂ) {M : Fin 4 → ℝ}
    (hM : ∀ i, 0 ≤ M i) (hp : ∀ k i a, ‖p k i a‖ ≤ M i) (ho : ∀ k i, ‖o k i‖ ≤ M i)
    (h0 : ∀ k, o k 0 = 0 ∧ (∀ a, p k 0 (.inl a) = 0) ∧ ∀ l e, l ≠ k → p k 0 (.inr (l,e)) = 0)
    (h2 : ∀ k a, p k 2 a = 0) (hd : ∀ k e, p k 1 (.inr e) = 0 ∧ p k 3 (.inr e) = 0) :
    ∑ k, ‖con (p k) (o k) (res b ε μ P hor d J c R₀ ρ τ O N I (u k) (hu k))‖ ≤
      (∏ i, M i) * (η * Zeff b ε P hor d J c R₀ N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h m I hI u hu) (Finset.prod_nonneg fun i _ => hM i))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => con_on _ _ (hp k) (ho k) _ _ fun v hv => ?_
  by_contra hc
  push_neg at hc
  refine hv ⟨?_, ?_, fun e => ⟨fun q => hc 1 (by rw [q]; exact (hd k e).1),
    fun q => hc 3 (by rw [q]; exact (hd k e).2)⟩⟩
  · have := hc 0
    rcases hv0 : v 0 with _ | (a | ⟨l,e⟩)
    · exact (this (by rw [hv0]; exact (h0 k).1)).elim
    · exact (this (by rw [hv0]; exact (h0 k).2.1 a)).elim
    · by_cases hl : l = k
      · exact ⟨e, by rw [hl]⟩
      · exact (this (by rw [hv0]; exact (h0 k).2.2 l e hl)).elim
  · rcases hv2 : v 2 with _ | a
    · rfl
    · exact (hc 2 (by rw [hv2]; exact h2 k a)).elim

theorem Local4.use (h : Local4 b ε μ P hor d J (T := T) c R₀ ρ τ O N η) {I : Fin m → Set ℝ}
    (hI : Bins J m I) (u : Fin m → Fin m → T → ℝ) (hu : ∀ k l t, 0 ≤ u k l t ∧ u k l t ≤ J)
    (p : Fin m → Fin m → Fin 4 → Coord T (Pl d) (Fin m × E) → ℂ) (o : Fin m → Fin m → Fin 4 → ℂ)
    {M : Fin 4 → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hp : ∀ k l i a, ‖p k l i a‖ ≤ M i) (ho : ∀ k l i, ‖o k l i‖ ≤ M i)
    (h0 : ∀ k l, o k l 0 = 0 ∧ (∀ a, p k l 0 (.inl a) = 0) ∧ ∀ j e, j ≠ k → p k l 0 (.inr (j,e)) = 0)
    (h2 : ∀ k l, o k l 2 = 0 ∧ (∀ a, p k l 2 (.inl a) = 0) ∧ ∀ j e, j ≠ l → p k l 2 (.inr (j,e)) = 0)
    (hd : ∀ k l e, p k l 1 (.inr e) = 0 ∧ p k l 3 (.inr e) = 0) :
    ∑ k, ∑ l, ‖con (p k l) (o k l) (res b ε μ P hor d J c R₀ ρ τ O N I (u k l) (hu k l))‖ ≤
      (∏ i, M i) * (η * Zeff b ε P hor d J c R₀ N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h m I hI u hu) (Finset.prod_nonneg fun i _ => hM i))
  simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    con_on _ _ (hp k l) (ho k l) _ _ fun v hv => ?_
  by_contra hc
  push_neg at hc
  have pick {i : Fin 4} {j : Fin m} (hj : o k l i = 0 ∧ (∀ a, p k l i (.inl a) = 0) ∧
      ∀ j' e, j' ≠ j → p k l i (.inr (j',e)) = 0) : ∃ e, v i = some (.inr (j,e)) := by
    have := hc i
    rcases hv0 : v i with _ | (a | ⟨j',e⟩)
    · exact (this (by rw [hv0]; exact hj.1)).elim
    · exact (this (by rw [hv0]; exact hj.2.1 a)).elim
    · by_cases hl : j' = j
      · exact ⟨e, by rw [hl]⟩
      · exact (this (by rw [hv0]; exact hj.2.2 j' e hl)).elim
  exact hv ⟨pick (h0 k l), pick (h2 k l), fun e => ⟨fun q => hc 1 (by rw [q]; exact (hd k l e).1),
    fun q => hc 3 (by rw [q]; exact (hd k l e).2)⟩⟩

end FH.Q84.Need
#print axioms FH.Q84.Need.Local3.use
#print axioms FH.Q84.Need.Local4.use
