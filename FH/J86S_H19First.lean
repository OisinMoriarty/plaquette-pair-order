/-
H19, first bound.  The time sum is over Fin Q.J, with Q.J ≤ A * β
(A = 1/τ in the application).  The 2N oriented link count is explicit.
-/
import FH.J86S_Majorant

open MeasureTheory FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.J86S

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {w : Link L → ℝ} {q e : Index Q → ℝ}
  {H K E A β δ : ℝ}

theorem link_count (L : ℕ) [NeZero L] :
    (Fintype.card (Link L) : ℝ) = 2 * Nn L := by
  simp only [Link, HI.Site, Fintype.card_prod, ZMod.card, Fintype.card_bool, Nn]
  push_cast
  ring

theorem index_count (Q : HR.Path L) :
    (Fintype.card (Index Q) : ℝ) = 2 * (Nn L * Q.J) := by
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin, link_count]
  ring

/-- Conversion from the H20 time-slice estimate. -/
theorem sum_cells {R : ℝ}
    (hq : ∀ k : Fin Q.J, ∑ i, q (i,k) ≤ R * Nn L) :
    ∑ z, q z ≤ R * (Nn L * Q.J) := by
  rw [Fintype.sum_prod_type_right q]
  refine (Finset.sum_le_sum fun k _ => hq k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Uniform per-link residual, with both orientations paid. -/
theorem residual_sum (he : ∀ z, e z ≤ E) :
    ∑ z, e z ≤ 2 * E * (Nn L * Q.J) := by
  refine (Finset.sum_le_sum fun z _ => he z).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, index_count]
  exact le_of_eq (by ring)

theorem sum_one_per_cell (Q : HR.Path L) (w : Link L → ℝ) :
    ∑ z : Index Q, w z.1 = Q.J * ∑ i, w i := by
  rw [Fintype.sum_prod_type_right (fun z : Index Q => w z.1)]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Unsimplified estimate.  In particular no upper bound on δ, β or H
is needed, and the residual can be controlled after summation. -/
theorem Samples.raw [IsProbabilityMeasure Q.ℙ] (h : Samples Q f d w q e)
    (hH : 0 ≤ H) (ho : ∀ k : Fin Q.J, H18Cell Q f d k H) :
    ∃ g, Control Q f d g ∧ budget Q g ≤ 2 * (Q.J * (∑ i, w i) +
      (∑ z, e z) + (∑ z, q z) + 2 * (Nn L * Q.J) * H) := by
  obtain ⟨g,hg,hb⟩ := h.control hH ho
  refine ⟨g,hg,(Finset.sum_le_sum fun z _ => hb z).trans ?_⟩
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, sum_one_per_cell, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, index_count]
  exact le_rfl

/-- Constant before R₀.  A bounds rescaled time cells per unit β,
E bounds the summed sample residual per space-time volume,
K is the H20 constant, H the H18 oscillation-square constant. -/
def firstC (A E K H : ℝ) := 2 * A * (1 + E + K + 2 * H)

theorem firstC_nonneg (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    0 ≤ firstC A E K H := by unfold firstC; positivity

theorem Samples.first [IsProbabilityMeasure Q.ℙ] (h : Samples Q f d w q e)
    (hH : 0 ≤ H) (ho : ∀ k : Fin Q.J, H18Cell Q f d k H)
    (hK : 0 ≤ K) (hq : ∀ k : Fin Q.J, ∑ i, q (i,k) ≤ K * δ * Nn L)
    (hE : 0 ≤ E) (he : ∑ z, e z ≤ E * (Nn L * Q.J))
    (hJ : (Q.J : ℝ) ≤ A * β) (hd : δ ≤ 1) (hw : 0 ≤ ∑ i, w i) :
    ∃ g, Control Q f d g ∧
      budget Q g ≤ firstC A E K H * (Nn L * β + β * ∑ i, w i) := by
  obtain ⟨g,hg,hb⟩ := h.raw hH ho
  have hN : 0 ≤ Nn L := by unfold Nn; positivity
  have hq' : ∑ z, q z ≤ K * (Nn L * Q.J) :=
    (sum_cells hq).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK hd) (by positivity))
  let W := ∑ i, w i
  have hW : 0 ≤ W := hw
  refine ⟨g,hg,hb.trans ?_⟩
  calc
    _ ≤ 2 * (Q.J * W + E * (Nn L * Q.J) + K * (Nn L * Q.J)
          + 2 * (Nn L * Q.J) * H) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add le_rfl he) hq') le_rfl) (by norm_num)
    _ = 2 * Q.J * (W + (E + K + 2*H)*Nn L) := by ring
    _ ≤ 2 * (A*β) * ((1 + E + K + 2*H) * (Nn L + W)) := by
        have hp : 0 ≤ A*β := (Nat.cast_nonneg Q.J).trans hJ
        apply mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) _ (by positivity)
          (by positivity)
        nlinarith only [hN, mul_nonneg (show 0 ≤ E+K+2*H by positivity) hW]
    _ = firstC A E K H * (Nn L * β + β * ∑ i, w i) := by
        unfold firstC W
        ring

omit [NeZero L] in
theorem cells_of_scale {τ : ℝ} (ht : 0 < τ) (hb : β = τ * Q.J) :
    (Q.J : ℝ) ≤ τ⁻¹ * β := by rw [hb, inv_mul_cancel_left₀ ht.ne']

/-- The fixed matrix observable. -/
def exactMoment (D : Local) (p : Pt) (f : Link p.L → HI.Site p.L → ℝ)
    (d : Link p.L → ℝ) (i : Link p.L) : ℝ :=
  (HI.gib p.β (two (Hmu D p.L p.ε p.μ)) (Wfld f d i * Wfld f d i)).re

/-- Literal first H19 conclusion with HR.MM and the natural range used
in HR.H_12.  The fixed moment identity, H18 and H20 remain inputs. -/
theorem h19_first {D : Local} {p : Pt} {Q : HR.Path p.L}
    [IsProbabilityMeasure Q.ℙ] {f : Link p.L → HI.Site p.L → ℝ}
    {d : Link p.L → ℝ} {q e : Index Q → ℝ}
    (h : Samples Q f d (exactMoment D p f d) q e)
    (hH : 0 ≤ H) (ho : ∀ k : Fin Q.J, H18Cell Q f d k H)
    (hK : 0 ≤ K) (hq : ∀ k : Fin Q.J, ∑ i, q (i,k) ≤ K * δ * Nn p.L)
    (hE : 0 ≤ E) (he : ∑ z, e z ≤ E * (Nn p.L * Q.J))
    (hJ : (Q.J : ℝ) ≤ A * p.β) (hd : δ ≤ 1)
    (hw : 0 ≤ ∑ i, exactMoment D p f d i) :
    ∃ S : Link p.L → ℕ → ℝ, (∀ i, ∀ k < Q.J, 0 ≤ S i k ∧
      Q.SupL2 (fun s _ ω => Rt Q f d i k s ω) (S i k)) ∧
      ∑ i, ∑ k ∈ Finset.range Q.J, S i k ^ 2 ≤ firstC A E K H * MM D p f d := by
  obtain ⟨g,hg,hb⟩ := h.first hH ho hK hq hE he hJ hd hw
  obtain ⟨S, hS, heq⟩ := hg.toRange
  exact ⟨S,hS,heq.le.trans hb⟩

end FH.J86S
#print axioms FH.J86S.link_count
#print axioms FH.J86S.index_count
#print axioms FH.J86S.sum_cells
#print axioms FH.J86S.residual_sum
#print axioms FH.J86S.sum_one_per_cell
#print axioms FH.J86S.Samples.raw
#print axioms FH.J86S.firstC_nonneg
#print axioms FH.J86S.Samples.first
#print axioms FH.J86S.cells_of_scale
#print axioms FH.J86S.h19_first
