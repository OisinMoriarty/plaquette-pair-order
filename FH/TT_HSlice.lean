/-
TT: copy of FH.CY_HSlice with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Partition of the ordered clock simplex outside the integral hyperplanes.
-/
import FH.TT_HSpin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.AR
variable {J n : ℕ} {c : Fin (J+1)} {j : Fin (n+1)}
    {s t : ℝ} {u v : Fin n → ℝ} {i k : Fin n}

def splitIndex (c : Fin (J+1)) (u : Fin n → ℝ) : Fin (n+1) :=
  ⟨Nt u c.val,by
    unfold Nt
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem splitIndex_meas (c : Fin (J+1)) (n : ℕ) : Measurable (splitIndex c (n:=n)) := by
  apply measurable_to_countable'
  intro j
  have h : Measurable (fun u : Fin n → ℝ => Nt u c.val) :=
    (Nt_meas2 n).comp (measurable_id.prodMk measurable_const)
  rw [show splitIndex c ⁻¹' ({j} : Set (Fin (n+1))) =
    (fun u => Nt u c.val) ⁻¹' ({j.val} : Set ℕ) by ext u;simp [splitIndex,Fin.ext_iff]]
  exact h (measurableSet_singleton _)

theorem Periodic.slice (h : Periodic J u) (c : Fin (J+1)) :
    Slice c (splitIndex c u) u := by
  refine ⟨h,?_⟩
  intro i
  change u i < (c.val:ℝ) ↔ i.val < Nt u c.val
  rw [lt_Nt h.1.2]
  exact lt_iff_le_not_ge.trans ⟨fun r => r.1,fun r => ⟨r,fun p => (h.2 i).neq _ (le_antisymm r p)⟩⟩

theorem Slice.eq (h : Slice c j u) : splitIndex c u = j := by
  have a := h.good.slice c
  have z (i : Fin n) : i.val < (splitIndex c u).val ↔ i.val < j.val :=
    (a.cut i).symm.trans (h.cut i)
  apply Fin.ext
  by_contra he
  rcases lt_or_gt_of_ne he with hl|hl
  · exact lt_irrefl _ ((z ⟨(splitIndex c u).val,by omega⟩).mpr hl)
  exact lt_irrefl _ ((z ⟨j.val,by omega⟩).mp hl)

def chamber (c : Fin (J+1)) (j : Fin (n+1)) : Set (Fin n → ℝ) :=
  {u | Slice c j u}

theorem periodic_meas (J n : ℕ) : MeasurableSet {u : Fin n → ℝ | Periodic J u} := by
  refine (simp_meas n J).inter ?_
  change MeasurableSet {u : Fin n → ℝ | ∀ i, ∀ z : ℤ, u i ≠ z}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun z =>
    (show Measurable (fun u : Fin n → ℝ => u i) from measurable_pi_apply i) (measurableSet_singleton (z:ℝ)).compl

theorem chamber_meas (c : Fin (J+1)) (j : Fin (n+1)) : MeasurableSet (chamber c j) := by
  have e : chamber c j = {u | Periodic J u} ∩ (splitIndex c ⁻¹' {j}) :=
    Set.ext fun u => ⟨fun h => ⟨h.good,h.eq⟩,fun h => (show splitIndex c u = j from h.2) ▸
      (show Periodic J u from h.1).slice c⟩
  rw [e]
  exact (periodic_meas _ _).inter ((splitIndex_meas _ _) (measurableSet_singleton _))

theorem chamber_preserving (c : Fin (J+1)) (j : Fin (n+1)) :
    MeasurePreserving (spin c j) (volume.restrict (chamber c j))
      (volume.restrict (chamber (other c) (other j))) := by
  have e : spin c j ⁻¹' chamber (other c) (other j) = chamber c j := by
    ext u
    change Slice _ _ _ ↔ Slice _ _ _
    exact ⟨fun h => by simpa only [other_other,spin_back] using h.spin,Slice.spin⟩
  exact e ▸ (spin_preserving c j).restrict_preimage (chamber_meas _ _)

#print axioms chamber_preserving
end FH.CY.GT
