/-
FH.N8_Relief. A lower estimate at zero field with the wall price
included pairs with an upper estimate at a cheaper activity. Only the
cheaper price survives in the final error term.
-/
import FH.N8_Gauge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH
variable {P : Params} {Φ : FHG.MPot} {Q : Box} {lam : Record} {e : FHG.ExtM}
  {ε u A B R : ℝ} {x : Fin 3 → ℝ} {H h : ℝ≥0∞}

/-- The zero-activity convention is included. -/
theorem relief (hu : 0 < u) (hp : FHG.PotOkM ε Φ) (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites)
    (he : H = ⊤ → netCount Q lam = 0) (lh : h ≤ H) (hf : h ≠ ⊤)
    (hm : h.toReal * |(netCount Q lam : ℝ)| ≤ R)
    (lo : (A : EReal) ≤ logZ (FHG.Zo P (gOf H) 0 Φ e Q lam) + (Hm H (netCount Q lam) : EReal))
    (hi : logZ (FHG.Zo P (gOf h) (rev u x) Φ e Q lam) ≤ (B : EReal)) :
    logZ (FHG.Zo P (gOf H) 0 Φ e Q lam) - (((B-A+R) / u : ℝ) : EReal) ≤
      logZ (FHG.Zo P (gOf H) x Φ e Q lam) := by
  let d := max (H.toReal - h.toReal) 0
  have d0 : 0 ≤ d := le_max_right _ _
  have hg : gOf H ≤ Real.exp (-d) * gOf h := by
    unfold gOf
    rw [if_neg hf]
    by_cases hh : H = ⊤
    · rw [if_pos hh]; positivity
    · have ht := ENNReal.toReal_mono hh lh
      rw [if_neg hh, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by unfold d; rw [max_eq_left (by linarith)]; linarith)
  have ha : 0 ≤ gOf H := by unfold gOf; split <;> positivity
  have hfin : Hm H (netCount Q lam) ≠ ⊤ := by
    by_cases hh : H = ⊤
    · simp [Hm, he hh]
    · exact ENNReal.mul_ne_top hh (by finiteness)
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.sub_le_iff_le_add
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_sub] at lo
  refine direct hu hp lo ((pull ha d0 hg hs hi).trans (EReal.coe_le_coe_iff.mpr ?_))
  rw [Hm, ENNReal.toReal_mul, ENNReal.toReal_natCast, Int.cast_natAbs, Int.cast_abs]
  have a := mul_le_mul_of_nonneg_right (le_max_left (H.toReal - h.toReal) 0)
    (abs_nonneg (netCount Q lam : ℝ))
  unfold d
  linarith

#print axioms relief
end FH.N8
