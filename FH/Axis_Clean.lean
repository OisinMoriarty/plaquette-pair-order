/-
The zero-field integral lives on trajectories without crossed letters.
-/
import FH.Axis_Clock
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d

def Clear : Set (𝐘).Ω := {ω | ∀ k, (ω.1.2.1 k).1.skew = false}

theorem clear_meas : MeasurableSet (Clear b ε hor d) := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun c => ?_
  change MeasurableSet { _u : Fin c.1 → ℝ | ∀ k, (c.2.1 k).1.skew = false}
  exact measurableSet_setOf.mpr measurable_const

omit b in
theorem regular (l : Lt (FHG.tor d)) (h : l.skew = false) :
    l.mat D ε hor = l.mat D ε false := by
  rcases l with a | p | e | p | p | p | p | p
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd h (by simp [Lt.skew])
  · rfl
  · rfl
  · rfl

theorem killed (ω : (𝐘).Ω) (h : ω ∉ Clear b ε hor d) :
    swF b ε P hor d J 0 ω = 0 := by
  unfold Clear at h
  simp only [Set.mem_setOf, not_forall, Bool.not_eq_false] at h
  obtain ⟨k,hk⟩ := h
  unfold swF
  rw [Finset.prod_eq_zero (Finset.mem_univ k), zero_mul]
  simp [Lt.fy,hk]

theorem uncrossed_jet (ω : (𝐘).Ω) (h : ω ∈ Clear b ε hor d) (μ β : ℝ) :
    jet (Y:=(𝐘)) μ β ω = jet (Y:=(𝐙)) μ β ω := by
  unfold jet
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (rate b ε hor d μ β ω)
  intro k _
  have hk := h k
  simp only [Ysy,hk,Bool.false_eq_true,if_false,regular ε hor d _ hk]

theorem snapshot (θ : (𝐘).Ω) :
    stt (Y:=(𝐘)) θ = stt (Y:=(𝐙)) θ := funext (states b ε hor d θ)

theorem same_veto [NeZero d] (ω : Hs d) (θ : (𝐘).Ω) :
    veto b ε hor d J ω θ ↔ veto b ε false d J ω θ := by
  unfold veto
  rw [snapshot b ε hor d θ]

theorem same_marks [NeZero d] [NeZero J] (θ : (𝐘).Ω × Bool) :
    mkB b ε hor d J θ = mkB b ε false d J θ := by
  unfold mkB
  dsimp only
  rw [snapshot b ε hor d θ.1]
  rfl

theorem uncrossed_sw (ω : (𝐘).Ω) (h : ω ∈ Clear b ε hor d) :
    swF b ε P hor d J 0 ω = swF b ε P false d J 0 ω := by
  unfold swF
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) ?_
  · intro k _
    rw [sign b ε hor d ω,regular ε hor d _ (h k)]
  · unfold qin
    rw [snapshot b ε hor d ω]
    rfl
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.uncrossed_sw
#print axioms FH.RiskH.Axis.uncrossed_jet
#print axioms FH.RiskH.Axis.same_marks
