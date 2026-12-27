/-
TT: copy of FH.CY_HPeriod with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Transport all integrals of the primitive failed-state process along a clock rotation.
-/
import FH.TT_HVolume
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

theorem circle_integral (c : Fin (J+1)) {f g : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t ∧ t < J → g (turn c t) = f t) :
    (∫ t in (0:ℝ)..J, g t) = ∫ t in (0:ℝ)..J, f t := by
  have e : (Set.Ioc 0 (J:ℝ)) =ᵐ[volume] Set.Ico 0 (J:ℝ) := by
    have a : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff];simp
    have p : ∀ᵐ t : ℝ, t ≠ J := by rw [ae_iff];simp
    filter_upwards [a,p] with t h₀ hJ
    apply propext
    change 0 < t ∧ t ≤ J ↔ 0 ≤ t ∧ t < J
    exact ⟨fun h => ⟨h.1.le,lt_of_le_of_ne h.2 hJ⟩,fun h => ⟨lt_of_le_of_ne h.1 h₀.symm,h.2.le⟩⟩
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg J),
    intervalIntegral.integral_of_le (Nat.cast_nonneg J),Measure.restrict_congr_set e,
    ← (circle_preserves c).integral_comp (circle c).measurableEmbedding g]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [circle_eq c ht,h t ht]

theorem Orbit.process (h : Orbit a c ω ν) (hD : D.Good) (f : Option b.Λ → ℝ) :
    (∫ t in (0:ℝ)..J, ∑ x, f (stt ν t x)) = ∫ t in (0:ℝ)..J, ∑ x, f (stt ω t x) := by
  refine circle_integral c fun t ht => ?_
  rw [← Equiv.sum_comp a.site]
  exact Finset.sum_congr rfl fun x _ => congrArg f (h.value hD ht x)

theorem Orbit.failed (h : Orbit a c ω ν) (hD : D.Good) :
    Tfail J ν = Tfail J ω := by
  unfold Tfail
  refine circle_integral c fun t ht => ?_
  congr 1
  symm
  refine Finset.card_bij (fun x _ => a.site x) ?_ (fun x _ y _ h => a.site.injective h) ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [h.value hD ht];exact (Finset.mem_filter.mp hx).2⟩
  intro y hy
  obtain ⟨x,rfl⟩ := a.site.surjective y
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← h.value hD ht x];exact (Finset.mem_filter.mp hy).2⟩,rfl⟩

theorem Orbit.degree (h : Orbit a c ω ν) (hD : D.Good) :
    dtot ν = dtot ω := by
  obtain ⟨q,hq⟩ := h.matching hD
  unfold dtot
  rw [← Equiv.sum_comp q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hq i).2.letter]
  exact a.route.deg _

#print axioms Orbit.process
#print axioms Orbit.failed
end FH.CY.GT
