/-
Each live index embeds by its footprint. Every omitted fibre has zero
measure. No positivity or equality of the two total Γ values is used.
-/
import FH.Axis_Common
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) [NeZero d] [NeZero J] (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d
open FH.R6
local notation "𝐁" => F0B b ε P hor d J κ g
local notation "𝐅" => famC (𝐁)
local notation "𝐌" => pmC d J P hor
local notation "𝐇" => common b ε P d J κ g
local notation "𝐞" => forget b ε P hor d J κ g

theorem paired (Z : (𝐁).ι) : Match ((𝐅).lab Z) ((𝐇).lab ((𝐞) Z)) := by
  have h0 := Z.2.2.2.1
  have h1 := Z.2.2.2.2
  refine ⟨Clear b ε hor d ×ˢ Set.univ,(GZ b ε P hor d J κ Z.1).toReal,0,
    (clear_meas b ε hor d).prod MeasurableSet.univ,
    ENNReal.toReal_pos h0 h1,mute b ε P hor d J κ g Z,?_⟩
  have hval : pureValue b ε P d J κ Z.1 = fun ω θ =>
      (if cfg b ε hor d J Z.1 θ then f0 b ε P hor d J κ Z.1 ω θ 0 else 0) /
        ((GZ b ε P hor d J κ Z.1).toReal : ℂ) :=
    funext fun ω => funext (amputate b ε P hor d J κ Z.1 h0 h1 ω)
  change carrier b ε P d J g Z.1
    ((cropped b ε P false d J κ Z.1).prod ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)))
    (tag b ε false d J Z.1) (pureValue b ε P d J κ Z.1) = _
  rw [hval,tags b ε hor d J Z.1,pairLaw b ε P hor d J κ Z.1 h0 h1]
  rfl

theorem unpaired (h : FinCost b ε P hor d J κ) (Z : (𝐇).ι) (hz : Z ∉ Set.range (𝐞)) :
    Silent ((𝐇).lab Z) := by
  have h0 : GZ b ε P hor d J κ Z.1 = 0 := by
    by_contra hn
    exact hz ⟨⟨Z.1,Z.2.1,Z.2.2,hn,h Z.1 Z.2.1⟩,rfl⟩
  have hzero : cropped b ε P false d J κ Z.1 = 0 :=
    (joint b ε P hor d J κ Z.1).symm.trans (vanish b ε P hor d J κ Z.1 h0)
  have mzero : ((𝐇).lab Z).π₀ = 0 := by
    change (cropped b ε P false d J κ Z.1).prod ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) = 0
    rw [hzero,Measure.zero_prod]
  unfold Silent
  rw [mzero]
  simp

def family (h : FinCost b ε P hor d J κ) : Family (𝐅) (𝐇) where
  e := 𝐞
  pair := paired b ε P hor d J κ g
  tail := unpaired b ε P hor d J κ g h

end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.family
