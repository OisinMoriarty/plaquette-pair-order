/-
FH.N8_Conv. The two Jensen steps of F.6 by one Hölder inequality.
All logarithms remain extended until an intervening finite value
has been chosen, so no finiteness hypothesis on the target is needed.
-/
import FH.P_Hold
import FH.K_D16
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.P FH.K
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : FHG.MPot} {Q : Box} {lam : Record} {e : FHG.ExtM}
  {ε g : ℝ} {x y : Fin 3 → ℝ}

/-- Arbitrary conditional exterior and arbitrary real pin activity. -/
theorem log_holder {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1)
    (hp : FHG.PotOkM ε Φ) {A B : ℝ}
    (u : logZ (FHG.Zo P g x Φ e Q lam) ≤ (A : EReal))
    (v : logZ (FHG.Zo P g y Φ e Q lam) ≤ (B : EReal)) :
    logZ (FHG.Zo P g (fun i => α * x i + β * y i) Φ e Q lam) ≤
      ((α * A + β * B : ℝ) : EReal) := by
  rw [up_iff] at u v ⊢
  refine le_trans (b := FHG.Zo P g x Φ e Q lam ^ α * FHG.Zo P g y Φ e Q lam ^ β) ?_ ?_
  · unfold FHG.Zo FHG.ZoF FHG.kernelF
    simp only [mul_one]
    refine hol_sum ha hb hab fun n => hol_sum ha hb hab fun ev => hol_int ha hb hab _
      (weight_meas hp _ _ _ _ _ _ _ _ _) (weight_meas hp _ _ _ _ _ _ _ _ _) fun ts => ?_
    unfold weight; dsimp only
    split_ifs
    · have eq : ∀ c : Fin 3 → ℝ, ∑ i, (α * x i + β * y i) * c i =
          α * ∑ i, x i * c i + β * ∑ i, y i * c i := fun c => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [eq]
      exact hol_pt ha hb hab _ _ _ _ _
    · exact zero_le _
  · refine (mul_le_mul' (ENNReal.rpow_le_rpow u ha.le) (ENNReal.rpow_le_rpow v hb.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    ring_nf

def rev (u : ℝ) (x : Fin 3 → ℝ) := fun i => -(u * x i)

/-- If the reversed tilt costs at most E above a lower estimate for the
    zero-field kernel, the direct tilt loses at most E/u. -/
theorem direct {u A E : ℝ} (hu : 0 < u) (hp : FHG.PotOkM ε Φ)
    (lo : (A : EReal) ≤ logZ (FHG.Zo P g 0 Φ e Q lam))
    (hi : logZ (FHG.Zo P g (rev u x) Φ e Q lam) ≤ ((A + E : ℝ) : EReal)) :
    logZ (FHG.Zo P g 0 Φ e Q lam) - ((E / u : ℝ) : EReal) ≤ logZ (FHG.Zo P g x Φ e Q lam) := by
  by_contra! h
  obtain ⟨a, ha, hb⟩ := EReal.exists_between_coe_real h
  have pos : 0 < 1 + u := by positivity
  have t := log_holder (α := u / (1+u)) (β := 1 / (1+u))
    (by positivity) (by positivity) (by field_simp; ring) hp ha.le hi
  have hz : (fun i => u / (1+u) * x i + 1 / (1+u) * rev u x i) = (0 : Fin 3 → ℝ) := by
    funext i
    simp only [Pi.zero_apply, rev]
    ring
  rw [hz] at t
  have p := EReal.coe_le_coe_iff.mp (lo.trans t)
  have r : u / (1+u) * a + 1 / (1+u) * (A+E) ≤ a + E/u := by
    field_simp at p ⊢
    nlinarith
  apply hb.not_ge
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_add]
  exact t.trans (EReal.coe_le_coe_iff.mpr r)

#print axioms direct
end FH.N8
