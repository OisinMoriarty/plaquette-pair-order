/-
TT: copy of FH.CY_HVolume with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
The piecewise translation as a measurable equivalence with its exact Haar law.
-/
import FH.TT_HOrbit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

def across (c : Fin (J+1)) (t : ℝ) :=
  if t ∈ Set.Ico 0 (J:ℝ) then turn c t else t

theorem across_meas (c : Fin (J+1)) : Measurable (across c) :=
  Measurable.ite measurableSet_Ico (turn_meas c) measurable_id

theorem across_back (c : Fin (J+1)) (t : ℝ) : across (other c) (across c t) = t := by
  by_cases h : t ∈ Set.Ico 0 (J:ℝ)
  · have ht : turn c t ∈ Set.Ico 0 (J:ℝ) := turn_mem c h
    simp only [across,if_pos h,if_pos ht,turn_back c h]
  simp [across,h]

def circle (c : Fin (J+1)) : ℝ ≃ᵐ ℝ :=
  ⟨⟨across c,across (other c),across_back c,by simpa using across_back (other c)⟩,
    across_meas c,across_meas _⟩

theorem circle_eq (c : Fin (J+1)) (h : 0 ≤ t ∧ t < J) :
    circle c t = turn c t := if_pos (show t ∈ Set.Ico 0 (J:ℝ) from h)

theorem ico_parts (c : Fin (J+1)) :
    (volume : Measure ℝ).restrict (Set.Ico 0 (J:ℝ)) =
      volume.restrict (Set.Ico 0 (c.val:ℝ)) + volume.restrict (Set.Ico (c.val:ℝ) (J:ℝ)) := by
  have h₀ : 0 ≤ (c.val:ℝ) := by positivity
  have h₁ : (c.val:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  rw [← Set.Ico_union_Ico_eq_Ico h₀ h₁]
  exact Measure.restrict_union (Set.disjoint_left.mpr fun _ h g => h.2.not_ge g.1)
    measurableSet_Ico

theorem shift_part (c : Fin (J+1)) (a b a' b' z : ℝ)
    (h₁ : a' = a+z) (h₂ : b' = b+z)
    (he : ∀ t ∈ Set.Ico a b, circle c t = t+z) :
    Measure.map (circle c) (volume.restrict (Set.Ico a b)) = volume.restrict (Set.Ico a' b') := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) z).restrict_preimage
    (measurableSet_Ico (a:=a') (b:=b'))
  have h : (fun t => t+z) ⁻¹' Set.Ico a' b' = Set.Ico a b := by ext t; simp [h₁,h₂]
  rw [h] at hp
  refine Eq.trans (Measure.map_congr ?_) hp.map_eq
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact he t ht

theorem circle_preserves (c : Fin (J+1)) :
    MeasurePreserving (circle c) (volume.restrict (Set.Ico 0 (J:ℝ)))
      (volume.restrict (Set.Ico 0 (J:ℝ))) := by
  refine ⟨(circle c).measurable,?_⟩
  conv_lhs => rw [ico_parts c,Measure.map_add _ _ (circle c).measurable]
  conv_rhs => rw [ico_parts (other c),add_comm]
  have := split_time c
  congr 1
  · refine shift_part c _ _ _ _ (other c).val (by ring) this.symm ?_
    intro t ht
    rw [circle_eq c ⟨ht.1,by linarith [ht.2,Nat.cast_nonneg (α:=ℝ) (other c).val]⟩,
      turn,if_pos ht.2]
  refine shift_part c _ _ _ _ (-(c.val:ℝ)) (by ring) (by linarith) ?_
  intro t ht
  rw [circle_eq c ⟨le_trans (Nat.cast_nonneg _) ht.1,ht.2⟩,turn,if_neg ht.1.not_gt,sub_eq_add_neg]

#print axioms circle_preserves
end FH.CY.GT
