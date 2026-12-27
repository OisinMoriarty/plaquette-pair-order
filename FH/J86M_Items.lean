/-
H.13 fixed-point output in the numbering of FH.HY.p15 and CovItems.
This file does not assert that a given model's derivatives have the
required representations. That identification is a stated input.
-/
import FH.J86M_Series
import FH.J86S_Pointwise

open MeasureTheory FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.J86M

/-- C for the five corrections only. It is independent of δ, the
number of samples, the book, L, β and the path law. -/
def coeff (K C D F : ℝ) : ℝ := 128 * K * C^2 * D + 8 * K + 1024 * K * F * C * D

theorem coeff_nonneg {K C D F : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F) :
    0 ≤ coeff K C D F := by unfold coeff; positivity

/-- The mixed-current indices of the joining partitions, zero based. -/
def Targets (T : Fin 11 → ℝ) (Cs δ N β B : ℝ) : Prop :=
  ∀ j, j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 8 ∨ j = 9 → T j ≤ Cs * δ * (N * β + B)

theorem Targets.mono {T : Fin 11 → ℝ} {Cs Cs' δ N β B : ℝ}
    (h : Targets T Cs δ N β B) (he : Cs ≤ Cs') (hδ : 0 ≤ δ) (hb : 0 ≤ N * β + B) :
    Targets T Cs' δ N β B :=
  fun j hj => (h j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hδ) hb)

private theorem absorb {N J β B b δ p q D Cs : ℝ}
    (hN : 0 ≤ N) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hj : J ≤ D * β) (hb : b ≤ B)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p * D ≤ Cs) (hq' : q ≤ Cs) :
    p * δ * (N * J) + q * δ * b ≤ Cs * δ * (N * β + B) := by
  rw [mul_add (Cs * δ)]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ p * δ * (N * (D * β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hN) (mul_nonneg hp hδ)
      _ = (p * D) * δ * (N * β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp' hδ) (mul_nonneg hN hβ)
  · exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hq hδ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hδ) hB)

section AtPoint
variable {L : ℕ} [NeZero L] {α : Type*}
  (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
  (A : J86.Book L Q.J α) (K : ℝ)

/-- The five identities to obtain from the probed expansion.
The argument α labels individual potentials, not distinct supports.
The two mirrors are separate and need not coincide. -/
def Identified (T : Fin 11 → ℝ) : Prop :=
  ∃ (U : α → VV L Q.J → Q.Ω → ℂ)
    (V : Bool → α → AV L Q.J → Q.Ω → ℂ)
    (W : Bool → α → AVV L Q.J → Q.Ω → ℂ),
    (∀ a, VVEntry Q f A K a (U a)) ∧
    (∀ j a, AVEntry Q f d A K a (V j a)) ∧
    (∀ j a, AVVEntry Q f A K a (W j a)) ∧
    T 1 = (∫ ω, ∑' a, vvValue Q A a (U a) ω ∂Q.ℙ).re ∧
    T 2 = (∫ ω, ∑' a, avValue Q A a (V false a) ω ∂Q.ℙ).re ∧
    T 3 = (∫ ω, ∑' a, avValue Q A a (V true a) ω ∂Q.ℙ).re ∧
    T 8 = (∫ ω, ∑' a, avvValue Q f A a (W false a) ω ∂Q.ℙ).re ∧
    T 9 = (∫ ω, ∑' a, avvValue Q f A a (W true a) ω ∂Q.ℙ).re

variable {Q f d A K} [Countable α] {C D F δ β B : ℝ} {T : Fin 11 → ℝ}
  {S : Link L × Fin Q.J → ℝ}

/-- Separate the microscopic conversion factors and the H18 constant.
The field budget B may be exactly the one in CovItems. -/
theorem items_fixed (hk : 0 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hβ : 0 ≤ β) (hj : (Q.J : ℝ) ≤ D * β)
    (hp : IsProbabilityMeasure Q.ℙ) (hδ : 0 ≤ δ) (h8 : A.H8 10 δ)
    (hcol : ∀ i x, |f i x| ≤ F) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hr : ∀ z, Q.SupL2 (field Q f d z) (S z)) (hb : ∑ z, S z ^ 2 ≤ B)
    (ht : Identified Q f d A K T) :
    Targets T (coeff K C D F) δ (Nn L) β B := by
  obtain ⟨U, V, W, hu, hv, hw, t1, t2, t3, t8, t9⟩ := ht
  have hu' := (vv_series (h8.mono (by norm_num)) hk hc ha hu).budget.real_part
  have hv' (j : Bool) := (av_series (h8.mono (by norm_num)) hk hc ha hr (hv j)).budget.real_part
  have hw' (j : Bool) := (avv_series h8 hk hc ha hp hf hcol (hw j)).budget.real_part
  have hN : 0 ≤ Nn L := by unfold Nn; positivity
  have hB : 0 ≤ B := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hb
  have h0 := coeff_nonneg hk hc hd hf
  have q1 : 0 ≤ 128 * K * C^2 * D := by positivity
  have q2 : 0 ≤ 8 * K := by positivity
  have q3 : 0 ≤ 1024 * K * F * C * D := by positivity
  have vbound := absorb hN hβ hB hδ hj hb (p := 128 * K * C^2) (by positivity) q2
    (Cs := coeff K C D F) (by unfold coeff; linarith) (by unfold coeff; linarith)
  have ubound := absorb hN hβ hB hδ hj hb (p := 64 * K * C^2) (q := 0) (by positivity)
    le_rfl (Cs := coeff K C D F) (by unfold coeff; linarith) h0
  have wbound := absorb hN hβ hB hδ hj hb (p := 1024 * K * F * C) (q := 0) (by positivity)
    le_rfl (Cs := coeff K C D F) (by unfold coeff; linarith) h0
  simp only [zero_mul, add_zero] at ubound wbound
  intro j hj'
  rcases hj' with rfl | rfl | rfl | rfl | rfl
  · rw [t1]; exact (le_abs_self _).trans (hu'.trans ubound)
  · rw [t2]; exact (le_abs_self _).trans ((hv' false).trans vbound)
  · rw [t3]; exact (le_abs_self _).trans ((hv' true).trans vbound)
  · rw [t8]; exact (le_abs_self _).trans ((hw' false).trans wbound)
  · rw [t9]; exact (le_abs_self _).trans ((hw' true).trans wbound)

end AtPoint

/-- A coefficient chosen before the book, threshold, torus, law and δ.
K is a jet normalization factor, C controls H18, and J ≤ D β.
The bound is uniform in the admissible real and imaginary choices. -/
theorem items_of_H11 {ℓ : ℝ × ℝ → ℝ} (h11 : HI.H_11 ℓ)
    {K C D : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u →
      ∀ (f : Link L → HI.Site L → ℝ), PartOf ℓ p u f →
      ∀ (d : Link L → ℝ) (Q : HR.Path L) (β : ℝ), 0 ≤ β → (Q.J : ℝ) ≤ D * β →
      IsProbabilityMeasure Q.ℙ →
      ∀ (α : Type*) [Countable α] (A : J86.Book L Q.J α) (δ : ℝ), 0 ≤ δ → A.H8 10 δ →
      (∀ k : Fin Q.J, H18Cell Q f d k C) →
      ∀ (S : Link L × Fin Q.J → ℝ) (B : ℝ),
      (∀ z, Q.SupL2 (field Q f d z) (S z)) → (∑ z, S z ^ 2) ≤ B →
      ∀ T, Identified Q f d A K T → Targets T Cs δ (Nn L) β B := by
  obtain ⟨F, hf, hF⟩ := J86S.pointwise h11
  refine ⟨coeff K C D F, coeff_nonneg hk hc hd hf, ?_⟩
  intro L nz ev p u pu f hpart d Q β hβ hj hp α ct A δ hδ h8 ha S B hr hb T ht
  exact items_fixed hk hc hd hf hβ hj hp hδ h8 (hF L ev p u pu f hpart) ha hr hb ht

end FH.J86M
#print axioms FH.J86M.coeff_nonneg
#print axioms FH.J86M.Targets.mono
#print axioms FH.J86M.items_fixed
#print axioms FH.J86M.items_of_H11
