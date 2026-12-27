/-
The two axis choices share every trajectory coordinate. The weighted
entries differ, but the failed process, footprint and support do not.
-/
import FH.PC_A10
import FH.Axis_Generic
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d

theorem states (ω : (𝐘).Ω) (t : ℝ) :
    stt (Y:=(𝐘)) ω t = stt (Y:=(𝐙)) ω t :=
  Gen.states (𝐙) (𝐘).m0 (𝐘).m1 ω t

theorem consistent (ω : (𝐘).Ω) :
    Valid (Y:=(𝐘)) true ω ↔ Valid (Y:=(𝐙)) true ω :=
  Gen.consistent (𝐙) (𝐘).m0 (𝐘).m1 ω

theorem footprint (ω : (𝐘).Ω) : foot (Y:=(𝐘)) 1 J ω = foot (Y:=(𝐙)) 1 J ω :=
  Gen.footprint (𝐙) (𝐘).m0 (𝐘).m1 1 J ω

theorem marked [NeZero d] {Z : Finset (Sl d × Fin J)} (ω : (𝐘).Ω) :
    cfg b ε hor d J Z ω ↔ cfg b ε false d J Z ω := by
  exact and_congr (consistent b ε hor d ω)
    (and_congr_right fun _ => iff_of_eq (congrArg (· ⊆ Z) (footprint b ε hor d J ω)))

theorem support (Z : Finset (Sl d × Fin J)) :
    FH.PC.refZ b ε hor d J Z = FH.PC.refZ b ε false d J Z :=
  Gen.support (𝐙) (𝐘).m0 (𝐘).m1 1 J Z

theorem sign (ω : (𝐘).Ω) (k : Fin ω.1.1) :
    sgnv (Y:=(𝐘)) ω k = sgnv (Y:=(𝐙)) ω k :=
  Gen.sign (𝐙) (𝐘).m0 (𝐘).m1 ω k

theorem rate (μ β : ℝ) (ω : (𝐘).Ω) :
    decay (Y:=(𝐘)) μ β ω = decay (Y:=(𝐙)) μ β ω :=
  Gen.rate (𝐙) (𝐘).m0 (𝐘).m1 μ β ω

theorem incline (Z : Finset (Sl d × Fin J)) (ω : (𝐘).Ω) :
    AR.tilt (Y:=(𝐘)) κ 18 1 (gtF D ε) J Z ω =
    AR.tilt (Y:=(𝐙)) κ 18 1 (gtF D ε) J Z ω :=
  Gen.tilt (𝐙) (𝐘).m0 (𝐘).m1 κ 18 1 (gtF D ε) J Z ω

end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.support
#print axioms FH.RiskH.Axis.incline
